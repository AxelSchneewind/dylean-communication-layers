module

public import DY.Trace
public import DY.Bytes
public import DY.Label.Basic
public import DY.Actions.PersistentLocalState
import DY.Meta.Step

import all DY.Trace.Invariant

public import DyleanExtensions
public import DyleanExtensions.Trace.Reachability
public import DyleanExtensions.Trace.Invariant
public import DyleanExtensions.Manipulation

import all DY.Trace.Manipulation

namespace DY.Communication.AuthenticatedConfidential

variable [Bytes.Def]

section Execution

namespace Compromise

-- use with ProtocolEvent
public
inductive Event where
  -- all past and future messages of/to participant affected
  | Confidentiality (participant: Participant)
  | Authentication (participant: Participant)
  -- one specific message affected
  | MessageConfidentiality (participant: Participant) (handle : Nat)
  -- send then compromise then receive
  -- | MessageAuthentication (participant: Participant) (handle : Nat)
  -- cases for individual messages (see PersistentLocalState)
  -- compromise events for forward-secrecy/missing forward-secrecy
  deriving DecidableEq


public
def Event.participant (e : Event) : Participant := match e with
    | Event.Confidentiality participant => participant
    | Event.Authentication participant => participant
    | Event.MessageConfidentiality participant _ => participant
    -- | Event.MessageAuthentication participant _ => participant

public
abbrev TracePart.Exec := Event

public
instance : Repr Event where
  reprPrec e _ := match e with
        | Event.Confidentiality participant => "compromised authentication of " ++ participant
        | Event.Authentication participant => "compromised confidentiality of " ++ participant
        | Event.MessageConfidentiality _participant handle => "compromised confidentiality of message " ++ (repr handle)
        -- | Event.MessageAuthentication participant => "compromised confidentiality of " ++ participant


end Compromise



public
structure TracePart.Exec where
  payload : Bytes
  sender : Participant
  receiver : Participant
  deriving DecidableEq

public
instance [Repr Bytes] : Repr TracePart.Exec where
  reprPrec e _ := "communication: " ++ (repr e.payload) ++ " (" ++ e.sender ++ " → " ++ e.receiver ++ ")"




variable [ExecTrace.Def]





section compromise
variable [ExecTrace has% Compromise]

public
def tryPublishMessage_ParticipantCompromised
  [ExecTrace.Has AuthenticatedConfidential.TracePart.Exec] [ExecTrace has% Network]
  (participant : Participant) (message_handle : Nat)  : Traceful Unit := do
  -- publish all past messages to participant
  let optentry : Option  TracePart.Exec ← getEntry? message_handle
  match optentry with
  | some msg_entry =>
    if msg_entry.receiver = participant then
      let _ ← Network.sendMessage msg_entry.payload
      pure ()
    else
      pure ()
  | none => pure ()

public
def tryPublishMessage_SingleMessageCompromised
  [ExecTrace.Has TracePart.Exec] [ExecTrace has% Network]
  (participant : Participant) (message_handle : Nat)  : Traceful Unit := do
      let optentry : Option AuthenticatedConfidential.TracePart.Exec ← getEntry? message_handle
      match optentry with
      | some msg_entry =>
        if msg_entry.receiver = participant then
          let _ ← Network.sendMessage msg_entry.payload
          pure ()
        else
          pure ()
      | none => pure ()

-- if there is a message at the given handle that is compromised by the given compromise event, publish it
public
def tryPublishCompromisedMessage
  [ExecTrace.Has TracePart.Exec] [ExecTrace has% Network]
  (compromise_handle message_handle : Nat) : Traceful Unit := do
    let comp_entry : Compromise.TracePart.Exec ← getEntryExtended compromise_handle
    match comp_entry with
    -- does not do anything
    | Compromise.Event.Authentication _ => pure ()

    -- publish all past messages to participant
    | Compromise.Event.Confidentiality comp_message_handle =>
      tryPublishMessage_ParticipantCompromised comp_message_handle message_handle

    -- publish single message to participant
    | Compromise.Event.MessageConfidentiality participant comp_message_handle =>
      if comp_message_handle = message_handle then
        tryPublishMessage_SingleMessageCompromised participant message_handle
      else
        pure ()

public
def publishCompromisedMessages
  [ExecTrace.Has TracePart.Exec] [ExecTrace has% Network]
  (compromise_handle : Nat): Traceful Unit := do
  -- publish messages that have previously been sent
  for i in (0...compromise_handle).toList do
    tryPublishCompromisedMessage compromise_handle i
  pure ()

end compromise






















@[expose]
public section compromise
variable [ExecTrace.Def] [ExecTrace has% Compromise]

def participantAuthenticationCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.at? i = some (Compromise.Event.Authentication participant)

def participantAuthenticationCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantAuthenticationCompromisedAt tr participant i

omit [ExecTrace has% Compromise]

def participantConfidentialityCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.at? i = some (Compromise.Event.Confidentiality participant)

def participantConfidentialityCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantConfidentialityCompromisedAt tr participant i

def singleMessageConfidentialityCompromisedAt
  [ExecTrace.Has TracePart.Exec]
  (tr : ExecTrace) (participant : Participant) (msg_handle comp_handle : Nat) : Prop
    := tr.at? comp_handle = some (Compromise.Event.MessageConfidentiality participant msg_handle)

def singleMessageConfidentialityCompromised
  [ExecTrace.Has TracePart.Exec]
  (tr : ExecTrace) (participant : Participant) (msg_handle : Nat) : Prop
    := ∃ comp_handle, singleMessageConfidentialityCompromisedAt tr participant msg_handle comp_handle

def messageConfidentialityCompromisedAt
  [ExecTrace.Has TracePart.Exec]
  (tr : ExecTrace) (receiver: Participant) (msg_handle comp_handle : Nat) : Prop
    := ∃ (entry: TracePart.Exec),
      (tr.at? msg_handle) = some entry
      ∧ entry.receiver = receiver
      ∧ (participantConfidentialityCompromisedAt tr receiver comp_handle
        ∨ singleMessageConfidentialityCompromisedAt tr receiver msg_handle comp_handle)

def messageConfidentialityCompromised
  [ExecTrace.Has TracePart.Exec]
  (tr : ExecTrace) (receiver: Participant) (msg_handle : Nat) : Prop
    := ∃ (entry: TracePart.Exec),
      (tr.at? msg_handle) = some entry
      ∧ entry.receiver = receiver
      ∧ (participantConfidentialityCompromised tr receiver
        ∨ singleMessageConfidentialityCompromised tr receiver msg_handle)

end compromise

public section messaging
variable [ExecTrace.Has TracePart.Exec]

-- definitions like MessageSentAt from Network.lean
@[expose, grind]
def authenticatedConfidentialMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat) :=
  tr.at? i = some (TracePart.Exec.mk bytes sender receiver)

@[expose, simp, grind]
def authenticatedConfidentialMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  ∃ i, authenticatedConfidentialMessageSentAt tr sender receiver bytes i



public section mono

theorem authenticatedConfidentialMessageSentAt.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
  := by unfold authenticatedConfidentialMessageSentAt; grind[Trace.at?.mono]

grind_pattern [grind_mono] authenticatedConfidentialMessageSentAt.mono =>
tr1 ≤ tr2, authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i


theorem authenticatedConfidentialMessageSentAt.mono' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i
  := by unfold authenticatedConfidentialMessageSentAt; grind[Trace.at?_eq_some_iff]

grind_pattern [grind_mono] authenticatedConfidentialMessageSentAt.mono' =>
tr1 ≤ tr2, i < tr1.length, authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i

theorem authenticatedConfidentialMessageSent.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSent tr1 sender receiver bytes → authenticatedConfidentialMessageSent tr2 sender receiver bytes
  := by
    unfold authenticatedConfidentialMessageSent
    have := authenticatedConfidentialMessageSentAt.mono tr1 tr2 sender receiver bytes
    grind[authenticatedConfidentialMessageSentAt.mono]

grind_pattern [grind_mono] authenticatedConfidentialMessageSent.mono =>
tr1 ≤ tr2, authenticatedConfidentialMessageSent tr1 sender receiver bytes

variable [ExecTrace has% Compromise]
omit [Bytes.Def]

theorem participantAuthenticationCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantAuthenticationCompromisedAt tr1 participant i → participantAuthenticationCompromisedAt tr2 participant i
  := by
    unfold participantAuthenticationCompromisedAt
    grind

grind_pattern [grind_mono] participantAuthenticationCompromisedAt.mono =>
tr1 ≤ tr2, participantAuthenticationCompromisedAt tr1 participant i

theorem participantAuthenticationCompromised.mono
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantAuthenticationCompromised tr1 participant → participantAuthenticationCompromised tr2 participant
    := by
      unfold participantAuthenticationCompromised
      unfold participantAuthenticationCompromisedAt
      grind

grind_pattern [grind_mono] participantAuthenticationCompromised.mono =>
tr1 ≤ tr2, participantAuthenticationCompromised tr1 participant

theorem participantConfidentialityCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantConfidentialityCompromisedAt tr1 participant i → participantConfidentialityCompromisedAt tr2 participant i
  := by
    unfold participantConfidentialityCompromisedAt
    grind

grind_pattern [grind_mono] participantConfidentialityCompromisedAt.mono =>
tr1 ≤ tr2, participantConfidentialityCompromisedAt tr1 participant i

theorem participantConfidentialityCompromised.mono
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantConfidentialityCompromised tr1 participant → participantConfidentialityCompromised tr2 participant
    := by
      unfold participantConfidentialityCompromised
      unfold participantConfidentialityCompromisedAt
      grind

grind_pattern [grind_mono] participantConfidentialityCompromised.mono =>
tr1 ≤ tr2, participantConfidentialityCompromised tr1 participant

theorem singleMessageConfidentialityCompromisedAt.mono
    [Bytes.Def]
    [ExecTrace.Has TracePart.Exec]
    (tr1 tr2 : ExecTrace) (participant : Participant) (message_handle i : Nat)
  : tr1 ≤ tr2
    → singleMessageConfidentialityCompromisedAt tr1 participant message_handle i → singleMessageConfidentialityCompromisedAt tr2 participant message_handle i
  := by
    unfold singleMessageConfidentialityCompromisedAt
    grind

grind_pattern [grind_mono] singleMessageConfidentialityCompromisedAt.mono =>
tr1 ≤ tr2, singleMessageConfidentialityCompromisedAt tr1 participant message_handle i

theorem singleMessageConfidentialityCompromised.mono
    [Bytes.Def]
    [ExecTrace.Has TracePart.Exec]
    (tr1 tr2 : ExecTrace) (participant : Participant) (message_handle : Nat)
  : tr1 ≤ tr2
    → singleMessageConfidentialityCompromised tr1 participant message_handle → singleMessageConfidentialityCompromised tr2 participant message_handle
  := by
    unfold singleMessageConfidentialityCompromised
    intro h_le pre
    obtain ⟨i, pre⟩ := pre
    refine ⟨i, ?_⟩
    grind[singleMessageConfidentialityCompromisedAt.mono]

grind_pattern [grind_mono] singleMessageConfidentialityCompromised.mono =>
tr1 ≤ tr2, singleMessageConfidentialityCompromised tr1 participant message_handle

theorem messageConfidentialityCompromisedAt.mono
    [Bytes.Def]
    [ExecTrace.Has TracePart.Exec]
    (tr1 tr2 : ExecTrace) (receiver: Participant) (message_handle i : Nat)
  : tr1 ≤ tr2
    → messageConfidentialityCompromisedAt tr1 receiver message_handle i → messageConfidentialityCompromisedAt tr2 receiver message_handle i
  := by
    unfold messageConfidentialityCompromisedAt
    grind[participantConfidentialityCompromisedAt.mono, singleMessageConfidentialityCompromisedAt.mono]

grind_pattern [grind_mono] messageConfidentialityCompromisedAt.mono =>
tr1 ≤ tr2, messageConfidentialityCompromisedAt tr1 receiver message_handle i

theorem messageConfidentialityCompromised.mono
    [Bytes.Def]
    [ExecTrace.Has TracePart.Exec]
  (tr1 tr2 : ExecTrace) (receiver: Participant) (message_handle : Nat) :
    tr1 ≤ tr2 → messageConfidentialityCompromised tr1 receiver message_handle → messageConfidentialityCompromised tr2 receiver message_handle
    := by
      unfold messageConfidentialityCompromised
      intro h_le pre
      obtain ⟨i, pre⟩ := pre
      refine ⟨i, ?_⟩
      grind[singleMessageConfidentialityCompromised.mono, participantConfidentialityCompromised.mono]

grind_pattern [grind_mono] messageConfidentialityCompromised.mono =>
tr1 ≤ tr2, messageConfidentialityCompromised tr1 receiver message_handle

end mono

end messaging


end Execution




























section Proof


public
abbrev TracePart.Proof := TracePart.Exec

public
instance: ProofTrace.Part TracePart.Exec TracePart.Proof := ProofTrace.Part.default TracePart.Exec

public
instance: ExecEntryAssociatedWithProofEntry TracePart.Exec TracePart.Proof where



namespace Compromise

public
abbrev TracePart.Proof := Event

public
instance: ProofTrace.Part TracePart.Exec TracePart.Proof := ProofTrace.Part.default TracePart.Exec

public
instance: ExecEntryAssociatedWithProofEntry TracePart.Exec TracePart.Proof where

public
instance
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def]
  : Trace.Invariant.Part TracePart.Proof
where
  Invariant tr entry := True -- participantConfidentialityCompromised tr.erase entry.participant


end Compromise






-- Differs from authenticated
public
def TracePart.baseAttackerKnows [ExecTrace.Def] [ExecTrace has% Compromise] [ExecTrace.Has TracePart.Exec]: Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows tr entry msg := entry.payload = msg ∧ (messageConfidentialityCompromised tr entry.receiver tr.length)

public
def Compromise.TracePart.baseAttackerKnows [ExecTrace.Def] : Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows _tr _entry _msg := False











namespace Compromise

omit [Bytes.Def]

@[grind .]
theorem confidentialityCompromisedAtFromProofTrace
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ProofTrace.Def]
  [ProofTrace.Has Compromise.TracePart.Exec]
  [ProofTrace.Part Compromise.TracePart.Exec Compromise.TracePart.Proof]
  (participant : Participant) (comp_handle : Nat) (tr : ProofTrace) :
  (tr.at? comp_handle = some (Compromise.Event.Confidentiality participant))
  ↔ participantConfidentialityCompromisedAt tr.erase participant comp_handle
  := by
    simp[participantConfidentialityCompromisedAt]
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    done

@[grind .]
theorem messageConfidentialityCompromisedAtFromProofTrace
  [Bytes.Def]
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ExecTrace has% AuthenticatedConfidential]
  [ProofTrace.Def]
  [ProofTrace.Has AuthenticatedConfidential.TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Exec]
  [ProofTrace.Part Compromise.TracePart.Exec Compromise.TracePart.Proof]
  (message_handle comp_handle : Nat) (entry : AuthenticatedConfidential.TracePart.Exec) (tr : ProofTrace)
  (msg_at?_x : tr.at? message_handle = some entry)
  (h_at?_x :
    tr.at? comp_handle = some (Compromise.Event.Confidentiality entry.receiver) ∨
    tr.at? comp_handle = some (Compromise.Event.MessageConfidentiality entry.receiver message_handle)
  )
  : messageConfidentialityCompromisedAt tr.erase entry.receiver message_handle comp_handle
  := by
    simp[messageConfidentialityCompromisedAt]
    refine ⟨entry, ?_, ?_ ⟩
    . simp[Trace.at?_eq_some_iff] at msg_at?_x
      simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
      grind
    constructor
    . grind
    . obtain l | r := h_at?_x
      . left
        simp[Trace.at?_eq_some_iff] at l
        simp[participantConfidentialityCompromisedAt, Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
        grind
      . right
        simp[Trace.at?_eq_some_iff] at r
        simp[singleMessageConfidentialityCompromisedAt, Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
        let ⟨h, r⟩ := r
        exists h
        done

@[grind .]
theorem authenticationCompromisedAtFromProofTrace
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ProofTrace.Def]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Part Compromise.TracePart.Exec Compromise.TracePart.Proof]
  (participant : Participant) (comp_handle : Nat) (tr : ProofTrace) :
  (tr.at? comp_handle = some (Compromise.Event.Authentication participant))
  ↔ participantAuthenticationCompromisedAt tr.erase participant comp_handle
  := by
    simp[participantAuthenticationCompromisedAt]
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    done

end Compromise

@[grind .]
theorem authenticationConfidentialMessageSentAtFromProofTrace
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Part TracePart.Exec TracePart.Proof]
  (sender receiver : Participant) (payload: Bytes) (msg_handle : Nat) (tr : ProofTrace) :
  ((tr.at? msg_handle = some ({sender, receiver, payload} : TracePart.Proof))) ↔ authenticatedConfidentialMessageSentAt tr.erase sender receiver payload msg_handle
  := by
    simp[authenticatedConfidentialMessageSentAt]
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    done


end Proof














public
class CommunicationInvariants [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] where
  authenticatedConfidential : ProofTrace → Participant → Participant → Bytes → Prop

  authenticatedConfidential_mono : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → authenticatedConfidential tr1 sender receiver payload →
    authenticatedConfidential tr2 sender receiver payload

grind_pattern [grind_mono] CommunicationInvariants.authenticatedConfidential_mono =>
tr1 ≤ tr2, CommunicationInvariants.authenticatedConfidential tr1 sender receiver payload

















-- Label to represent compromising a participants communication.
-- If this label is corrupt, all messages sent to this participant
-- can be read.
public
def ConfidentialCommunicationLabel
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  (participant : Participant) (msg_handle : Nat) : Label := {
  IsCorrupt tr := messageConfidentialityCompromised tr participant msg_handle
  isCorrupt_mono tr1 tr2 := messageConfidentialityCompromised.mono tr1 tr2 participant msg_handle
}

-- for bytes that have not yet been sent and the handle is thus unknown
public
def ConfidentialPreparedCommunicationLabel
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  (participant : Participant) : Label := {
  IsCorrupt tr := ∃ msg_handle, (∃ sender bytes, authenticatedConfidentialMessageSentAt tr sender participant bytes msg_handle) ∧ messageConfidentialityCompromised tr participant msg_handle
  isCorrupt_mono tr1 tr2 := by
    intro h_le h_pre
    have ⟨handle, ⟨ sender, bytes, sent⟩, h_pre ⟩ := h_pre
    refine ⟨handle, ⟨ sender, bytes, ?_ ⟩ , ?_⟩
    . grind
    . grind[messageConfidentialityCompromised.mono]
}

public
theorem ConfidentialPreparedCommunicationLabel_canflow_ConfidentialCommunicationLabel
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  (tr : ExecTrace) :
  (ConfidentialPreparedCommunicationLabel receiver).CanFlow (ConfidentialCommunicationLabel receiver msg_handle) tr
  := by
    simp[Label.CanFlow, ConfidentialPreparedCommunicationLabel, ConfidentialCommunicationLabel]
    intro trLater h_le comp
    refine ⟨msg_handle, ?_ ⟩
    simp[messageConfidentialityCompromised, authenticatedConfidentialMessageSentAt]
    let ⟨entry, ⟨ entry_at, receiver_eq, comp ⟩ ⟩ := comp
    constructor
    . refine ⟨entry.sender, entry.payload, ?_⟩
      rw[← receiver_eq]
      assumption
    . grind[messageConfidentialityCompromised]


-- entry invariant
public
instance
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]
  : Trace.Invariant.Part TracePart.Proof
where
  Invariant tr entry :=
      entry.payload.Publishable tr
    ∨ (entry.payload.KnowableBy (ConfidentialCommunicationLabel entry.receiver tr.length) tr
      ∧ (CommunicationInvariants.authenticatedConfidential tr entry.sender entry.receiver entry.payload))
