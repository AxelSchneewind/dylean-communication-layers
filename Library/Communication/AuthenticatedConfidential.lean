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






section compromise

variable [ExecTrace.Def] [ExecTrace has% Compromise]

public
def compromiseParticipantAuthentication
  (participant : Participant): Traceful Nat := do
  appendEntry (Compromise.Event.Authentication participant)

@[expose]
public
def participantAuthenticationCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.at? i = some (Compromise.Event.Authentication participant)

@[expose]
public
def participantAuthenticationCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantAuthenticationCompromisedAt tr participant i

omit [ExecTrace has% Compromise]

-- if there is a message at the given handle that is compromised by the given compromise event, publish it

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

public
def compromiseParticipantConfidentiality
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  (participant : Participant): Traceful Nat := do
  let r ← appendEntry (Compromise.Event.Confidentiality participant)
  publishCompromisedMessages r
  return r

@[expose]
public
def participantConfidentialityCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.at? i = some (Compromise.Event.Confidentiality participant)

@[expose]
public
def participantConfidentialityCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantConfidentialityCompromisedAt tr participant i

@[expose]
public
def singleMessageConfidentialityCompromisedAt
  [ExecTrace.Has TracePart.Exec]
  (tr : ExecTrace) (participant : Participant) (msg_handle comp_handle : Nat) : Prop
    := tr.at? comp_handle = some (Compromise.Event.MessageConfidentiality participant msg_handle)

@[expose]
public
def singleMessageConfidentialityCompromised
  [ExecTrace.Has TracePart.Exec]
  (tr : ExecTrace) (participant : Participant) (msg_handle : Nat) : Prop
    := ∃ comp_handle, singleMessageConfidentialityCompromisedAt tr participant msg_handle comp_handle

@[expose]
public
def messageConfidentialityCompromisedAt
  [ExecTrace.Has TracePart.Exec]
  (tr : ExecTrace) (receiver: Participant) (msg_handle comp_handle : Nat) : Prop
    := ∃ (entry: TracePart.Exec),
      (tr.at? msg_handle) = some entry
      ∧ entry.receiver = receiver
      ∧ (participantConfidentialityCompromisedAt tr receiver comp_handle
        ∨ singleMessageConfidentialityCompromisedAt tr receiver msg_handle comp_handle)

@[expose]
public
def messageConfidentialityCompromised
  [ExecTrace.Has TracePart.Exec]
  (tr : ExecTrace) (receiver: Participant) (msg_handle : Nat) : Prop
    := ∃ (entry: TracePart.Exec),
      (tr.at? msg_handle) = some entry
      ∧ entry.receiver = receiver
      ∧ (participantConfidentialityCompromised tr receiver
        ∨ singleMessageConfidentialityCompromised tr receiver msg_handle)

end compromise


public
instance [Repr Bytes] : Repr TracePart.Exec where
  reprPrec e _ := "communication: " ++ (repr e.payload) ++ " (" ++ e.sender ++ " → " ++ e.receiver ++ ")"


variable [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]

public
def sendAuthenticatedConfidential (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: TracePart.Exec)
  appendEntry entry

public
def receiveAuthenticatedConfidential (sender receiver : Participant) (handle: Nat): Traceful Bytes := do
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload


-- Attacker functions
public
def sendAuthenticatedConfidentialAttacker [ExecTrace has% Compromise]
  (sender receiver : Participant) (msg: Bytes) (comp_handle: Nat): Traceful Nat := do
  let comp_entry: Compromise.TracePart.Exec ← getEntryExtended comp_handle
  guard (comp_entry.participant = sender)
  let entry := ({sender, receiver, payload:=msg}: TracePart.Exec)
  appendEntry entry

public
def receiveAuthenticatedConfidentialAttacker [ExecTrace has% Compromise]
  (sender receiver : Participant) (handle comp_handle: Nat): Traceful Bytes := do
  let comp_entry: Compromise.TracePart.Exec ← getEntryExtended comp_handle
  guard (comp_entry.participant = receiver)
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload


-- definitions like MessageSentAt from Network.lean
@[expose, grind]
public
def authenticatedConfidentialMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat) :=
  tr.at? i = some (TracePart.Exec.mk bytes sender receiver)

@[expose, simp, grind]
public
def authenticatedConfidentialMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  ∃ i, authenticatedConfidentialMessageSentAt tr sender receiver bytes i

public
theorem authenticatedConfidentialMessageSent.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
  := by unfold authenticatedConfidentialMessageSentAt; grind[Trace.at?.mono]

grind_pattern [grind_mono] authenticatedConfidentialMessageSent.mono =>
tr1 ≤ tr2, authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i


public
theorem authenticatedConfidentialMessageSent.mono' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i
  := by unfold authenticatedConfidentialMessageSentAt; grind[Trace.at?_eq_some_iff]

grind_pattern [grind_mono] authenticatedConfidentialMessageSent.mono' =>
tr1 ≤ tr2, i < tr1.length, authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i

public
theorem authenticatedConfidentialMessage.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSent tr1 sender receiver bytes → authenticatedConfidentialMessageSent tr2 sender receiver bytes
  := by
    unfold authenticatedConfidentialMessageSent
    have := authenticatedConfidentialMessageSent.mono tr1 tr2 sender receiver bytes
    grind[authenticatedConfidentialMessageSent.mono]

grind_pattern [grind_mono] authenticatedConfidentialMessage.mono =>
tr1 ≤ tr2, authenticatedConfidentialMessageSent tr1 sender receiver bytes

variable [ExecTrace has% Compromise]
omit [Bytes.Def]


public
theorem participantAuthenticationCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantAuthenticationCompromisedAt tr1 participant i → participantAuthenticationCompromisedAt tr2 participant i
  := by
    unfold participantAuthenticationCompromisedAt
    grind

grind_pattern [grind_mono] participantAuthenticationCompromisedAt.mono =>
tr1 ≤ tr2, participantAuthenticationCompromisedAt tr1 participant i

public
theorem participantAuthenticationCompromised.mono
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantAuthenticationCompromised tr1 participant → participantAuthenticationCompromised tr2 participant
    := by
      unfold participantAuthenticationCompromised
      unfold participantAuthenticationCompromisedAt
      grind

grind_pattern [grind_mono] participantAuthenticationCompromised.mono =>
tr1 ≤ tr2, participantAuthenticationCompromised tr1 participant

public
theorem participantConfidentialityCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantConfidentialityCompromisedAt tr1 participant i → participantConfidentialityCompromisedAt tr2 participant i
  := by
    unfold participantConfidentialityCompromisedAt
    grind

grind_pattern [grind_mono] participantConfidentialityCompromisedAt.mono =>
tr1 ≤ tr2, participantConfidentialityCompromisedAt tr1 participant i

public
theorem participantConfidentialityCompromised.mono
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantConfidentialityCompromised tr1 participant → participantConfidentialityCompromised tr2 participant
    := by
      unfold participantConfidentialityCompromised
      unfold participantConfidentialityCompromisedAt
      grind

grind_pattern [grind_mono] participantConfidentialityCompromised.mono =>
tr1 ≤ tr2, participantConfidentialityCompromised tr1 participant

public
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

public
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

public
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

public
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









-- Differs from authenticated
public
def TracePart.baseAttackerKnows [ExecTrace.Def] [ExecTrace has% Compromise] [ExecTrace.Has TracePart.Exec]: Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows tr entry msg := entry.payload = msg ∧ (messageConfidentialityCompromised tr entry.receiver tr.length)

public
def Compromise.TracePart.baseAttackerKnows /-[ExecTrace.Def] [ExecTrace has% AuthenticatedConfidential.TracePart.Exec] [ExecTrace has% Compromise]-/: Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows _tr _entry _msg := False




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


-- if attacker learns bytes from entry,
-- then the bytes must be publishable
public
instance baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace has% Compromise]
  [ProofTrace has% Compromise]
  [Trace.Invariant has% Compromise]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.BaseAttackerKnows.Def]:
  Trace.publishable_of_baseAttackerKnows.Part TracePart.Proof TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro invBefore AttackerKnows
    simp [Trace.Invariant.Part.Invariant] at invBefore
    simp [TracePart.baseAttackerKnows, ProofTrace.Part.erase] at AttackerKnows
    let ⟨ b_eq_entry, comp ⟩ := AttackerKnows
    unfold Bytes.Publishable
    constructor
    . grind
    . unfold Label.CanFlow
      intro tr h_le _
      subst b
      simp at AttackerKnows
      have : (ConfidentialCommunicationLabel entry.receiver trBefore.length).IsCorrupt tr := by
        simp[ConfidentialCommunicationLabel]
        grind[messageConfidentialityCompromised.mono]
      obtain ⟨ pub, invBefore ⟩ := invBefore
      . grind
      . have : (entry.payload.label trBefore).CanFlow (ConfidentialCommunicationLabel entry.receiver trBefore.length) tr := by grind
        grind[Label.CanFlow]
      done

public
instance Compromise.baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]
  [ExecTrace has% Compromise]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]:
  Trace.publishable_of_baseAttackerKnows.Part Compromise.TracePart.Proof Compromise.TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro inv knows
    trivial


@[instance]
theorem compromiseParticipantAuthentication.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  (participant: Participant)
  : HoareTriple (compromiseParticipantAuthentication participant) (fun _ => True) (fun _ tr => participantAuthenticationCompromised tr.erase participant )
:= by
  unfold compromiseParticipantAuthentication
  let entry := Compromise.Event.Authentication participant
  step with ⟨ fun _ => entry ⟩ by
    simp[Trace.Invariant.Part.Invariant, ProofTrace.Part.erase]
    trivial
  unfold participantAuthenticationCompromised participantAuthenticationCompromisedAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_at_erase?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  grind








@[grind]
def publishCompromisedMessages.loopInv
  [ExecTrace.Def] [ProofTrace.Def]
  [ExecTrace has% Compromise]
  (comp_handle: Nat)
  (numbers: List Nat)
  : numbers.Cursor × PUnit → ProofTrace → Prop
:=
  fun (_, elements) tr =>
      True

theorem publishCompromisedMessages.loopInv_le
  [ExecTrace.Def] [ProofTrace.Def]
  [ExecTrace has% Compromise]
  (handle : Nat)
  (numbers: List Nat)
  (x: numbers.Cursor × PUnit)
  (tr1 tr2: ProofTrace)
  : tr1 ≤ tr2 →
    publishCompromisedMessages.loopInv handle numbers x tr1 →
    publishCompromisedMessages.loopInv handle numbers x tr2
:= by
  intro h_le inv_pre
  rw[loopInv]
  rw[loopInv] at inv_pre
  grind [participantConfidentialityCompromised.mono, publishCompromisedMessages.loopInv]

grind_pattern [grind_mono] publishCompromisedMessages.loopInv_le => tr1 ≤ tr2, publishCompromisedMessages.loopInv handle numbers x tr1


omit [Bytes.Def] in
theorem entry_at_implies_erase_entry_at_generic
  (ExecT : Type)
  [ExecTrace.Def] [ExecTrace.Has ExecT] [ProofTrace.Def]
  [inst : ProofTrace.Part ExecT ExecT]
  [ExecEntryAssociatedWithProofEntry ExecT ExecT]
  [ProofTrace.Has ExecT]
  (h : inst = ProofTrace.Part.default ExecT)
  (tr : ProofTrace) (x:Nat) (entry: ExecT)
  (h_at?_x : tr.at? x = some entry)
  : tr.erase.at? x = some entry
  := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff]
    grind[ProofTrace.Part.erase]

@[grind .]
theorem entry_at_implies_erase_entry_at
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ProofTrace.Def] [ProofTrace.Has TracePart.Exec]
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Exec) (h_at?_x : tr.at? x = some entry) : tr.erase.at? x = some entry
  := by
    apply entry_at_implies_erase_entry_at_generic (ExecT:=TracePart.Exec) (inst:=ProofTrace.Part.default TracePart.Exec) (by grind)
    grind

omit [Bytes.Def] in
@[grind .]
theorem Compromise.entry_at_implies_erase_entry_at
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ProofTrace.Def] [ProofTrace.Has TracePart.Exec]
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Exec) (h_at?_x : tr.at? x = some entry) : tr.erase.at? x = some entry
  := by
    apply entry_at_implies_erase_entry_at_generic (ExecT:=TracePart.Exec) (inst:=ProofTrace.Part.default TracePart.Exec) (by grind)
    grind

@[grind .]
theorem erase_entry_at_implies_entry_at
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ProofTrace.Def]
  [ProofTrace.Has TracePart.Exec]
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Exec)
  (h_at?_x : tr.erase.at? x = some entry)
  : tr.at? x = some entry := by
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase] at h_at?_x
    simp[Trace.at?_eq_some_iff]
    grind


@[instance]
public
theorem tryPublishMessage_ParticipantCompromised.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (participant: Participant) (msg_handle: Nat)
  : HoareTriple
    (tryPublishMessage_ParticipantCompromised participant msg_handle)
    (fun tr => participantConfidentialityCompromised tr.erase participant)
    (fun _i _tr => True)
:= by
  unfold tryPublishMessage_ParticipantCompromised

  -- getEntry comp_handle
  step

  split
  . split
    . rename_i entry getEntry_post h
      simp at getEntry_post
      obtain ⟨msg_proof_entry, entry_eq_proof_entry, proof_entry_inv, proof_entry_at⟩ := getEntry_post
      mark_non_monotone proof_entry_inv
      step by
        simp[Bytes.Publishable]
        simp[Trace.Invariant.Part.Invariant] at proof_entry_inv
        have : msg_proof_entry.payload = entry.payload := by
          rw[entry_eq_proof_entry]
          simp[ProofTrace.Part.erase]
          done
        have : msg_proof_entry.receiver = entry.receiver := by
          rw[entry_eq_proof_entry]
          simp[ProofTrace.Part.erase]
          done

        constructor
        . grind
        . obtain pub | ⟨ knowable, inv ⟩  := proof_entry_inv
          . grind
          . have : (ConfidentialCommunicationLabel participant msg_handle).IsCorrupt tr.erase := by
              simp[ConfidentialCommunicationLabel]
              refine ⟨msg_proof_entry, ?_⟩
              grind
            grind[Bytes.KnowableBy, Label.CanFlow]
      step
      trivial
    . rename_i h_optentry _
      clear h_optentry
      step
      trivial

  . rename_i h_optentry
    clear h_optentry
    step
    trivial


@[instance]
public
theorem tryPublishMessage_SingleMessageCompromised.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (participant : Participant) (msg_handle: Nat)
  : HoareTriple
    (tryPublishMessage_SingleMessageCompromised participant msg_handle)
    (fun tr => singleMessageConfidentialityCompromised tr.erase participant msg_handle)
    (fun _i _tr => True)
:= by
  unfold tryPublishMessage_SingleMessageCompromised

  -- getEntry comp_handle
  step

  split
  . rename_i entry getEntry_post
    simp at getEntry_post
    obtain ⟨msg_proof_entry, entry_eq_proof_entry, proof_entry_inv, proof_entry_at⟩ := getEntry_post
    mark_non_monotone proof_entry_inv

    split
    . step by
        simp[Bytes.Publishable]
        simp[Trace.Invariant.Part.Invariant] at proof_entry_inv
        have : msg_proof_entry.payload = entry.payload := by
          rw[entry_eq_proof_entry]
          simp[ProofTrace.Part.erase]
          done
        have : msg_proof_entry.receiver = entry.receiver := by
          rw[entry_eq_proof_entry]
          simp[ProofTrace.Part.erase]
          done

        constructor
        . grind
        . obtain pub | ⟨ knowable, inv ⟩  := proof_entry_inv
          . grind
          . have : (ConfidentialCommunicationLabel participant msg_handle).IsCorrupt tr.erase := by
              simp[ConfidentialCommunicationLabel]
              refine ⟨msg_proof_entry, ?_⟩
              grind
            grind[Bytes.KnowableBy, Label.CanFlow]
      step
      trivial

    step
    trivial

  . rename_i h_optentry
    clear h_optentry
    step
    trivial
  done







@[instance]
public
theorem tryPublishCompromisedMessage.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (comp_handle msg_handle: Nat)
  : HoareTriple
    (tryPublishCompromisedMessage comp_handle msg_handle)
    (fun _tr => True)
    (fun _i _tr => True)
:= by
  unfold tryPublishCompromisedMessage

  -- getEntry comp_handle
  step

  split
  . -- Event.Authenticated entry
    step
    trivial


  . -- Event.Confidentiality
    rename_i comp_entry participant getEntry_post
    have : participantConfidentialityCompromisedAt tr.erase participant comp_handle := by
      dsimp only[getEntryExtended.post] at *
      obtain ⟨proofEntry, entry_eq, _⟩ := getEntry_post
      have : proofEntry = Compromise.Event.Confidentiality participant := by
        simp [ProofTrace.Part.erase] at entry_eq
        grind
      grind

    -- getEntry?
    step by
      grind[participantConfidentialityCompromised, Compromise.Event.participant]

    trivial

  . -- Event.MessageConfidentiality
    split
    . rename_i participant comp_message_handle getEntry_post handles_eq
      have : singleMessageConfidentialityCompromisedAt tr.erase participant comp_message_handle comp_handle := by
        dsimp only[getEntryExtended.post] at *
        obtain ⟨comp_proof_entry, entry_eq, _⟩ := getEntry_post
        have : comp_proof_entry = Compromise.Event.MessageConfidentiality participant comp_message_handle := by
          simp [ProofTrace.Part.erase] at entry_eq
          grind
        simp[singleMessageConfidentialityCompromisedAt]
        grind
        done

      step by grind[singleMessageConfidentialityCompromised]

      trivial
    . step
      trivial
  done



@[instance]
public
theorem publishCompromisedMessages.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% Network]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Exec]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Exec]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (comp_handle: Nat)
  : HoareTriple
    (publishCompromisedMessages comp_handle)
    (fun tr => ∃ participant, participantConfidentialityCompromisedAt tr.erase participant comp_handle)
    (fun _i _tr => True)
:= by
  unfold publishCompromisedMessages

  step with ⟨({
    Inv  := loopInv comp_handle (0...comp_handle).toList, step := ?_
  }: LoopInvariantAndProof _ _) ⟩ by
    trivial

  step by grind
  trivial

  -- proof for loop step
  where finally
  . intro pref cur suff h b
    -- tryPublishCompromisedMessage
    step

    -- pure
    step
    cases x <;> simp[loopInv]
    done
  done



@[instance]
theorem compromiseParticipantConfidentiality.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% Network]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Exec]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Exec]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (participant: Participant)
  : HoareTriple (compromiseParticipantConfidentiality participant)
    (fun _ => True)
    (fun _ tr => participantConfidentialityCompromised tr.erase participant )
:= by
  unfold compromiseParticipantConfidentiality

  -- appendEntry
  let entry := Compromise.Event.Confidentiality participant
  step with ⟨ fun _ => entry ⟩ by
    simp[Trace.Invariant.Part.Invariant, ProofTrace.Part.erase]
    grind

  -- publishCompromisedMessages
  step by
    refine ⟨participant,?_⟩
    grind

  -- pure
  step

  unfold participantConfidentialityCompromised participantConfidentialityCompromisedAt
  have h_at?_r : tr.at? r = some (Compromise.Event.Confidentiality participant) := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_at_erase?_x : tr.erase.at? r = some (Compromise.Event.Confidentiality participant) := by
    simp[Trace.at?_eq_some_iff] at h_at?_r
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind

  grind


@[instance]
public
theorem sendAuthenticatedConfidentialAttacker.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (sender receiver: Participant)
  (msg: Bytes) (comp_handle: Nat)
  : HoareTriple
    (sendAuthenticatedConfidentialAttacker sender receiver msg comp_handle)
    (fun tr => msg.Publishable tr)
    (fun i tr => authenticatedConfidentialMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedConfidentialAttacker
  dsimp only
  -- getEntry
  step
  rename_i p; clear p
  -- guard
  step
  -- appendEntry
  let entry : TracePart.Exec := ({sender, receiver, payload:=msg}:TracePart.Exec)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]
    grind
  unfold authenticatedConfidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_at_erase?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  grind



@[instance]
public
theorem sendAuthenticatedConfidential.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendAuthenticatedConfidential sender receiver msg)
    (fun tr =>
      -- has to be ensured by higher layer, mainly concerning message label
      msg.KnowableBy (ConfidentialCommunicationLabel receiver tr.length) tr
      ∧ CommunicationInvariants.authenticatedConfidential tr sender receiver msg)
    (fun i tr => authenticatedConfidentialMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedConfidential
  dsimp only
  -- appendEntry
  let entry : TracePart.Exec := ({sender, receiver, payload:=msg}:TracePart.Exec)

  -- cannot mark pre non_monotone otherwise
  unfold Triple
  intro tr pre inv
  mark_non_monotone pre

  step with ⟨ fun _ => entry ⟩ by
    simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]
    grind
  unfold authenticatedConfidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_at_erase?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  grind

@[expose]
public
def receiveAuthenticatedConfidential.post
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  (sender receiver : Participant)
  (handle: Nat)
  (msg : Bytes) (tr:ProofTrace)
  := (msg.Invariant tr ∧
      (¬ msg.Publishable tr
        → ¬ participantConfidentialityCompromised tr.erase receiver
        → ¬ participantAuthenticationCompromised tr.erase sender
        → CommunicationInvariants.authenticatedConfidential tr sender receiver msg
      ) ∧
      (¬ participantAuthenticationCompromised tr.erase sender
        → authenticatedConfidentialMessageSentAt tr.erase sender receiver msg handle
      ))

variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]

public
theorem receiveAuthenticatedConfidential.post_le
  (sender receiver : Participant) (handle: Nat) (msg : Bytes) (tr1 tr2 : ProofTrace) :
  tr1 ≤ tr2 →
  receiveAuthenticatedConfidential.post sender receiver handle msg tr1 →
  receiveAuthenticatedConfidential.post sender receiver handle msg tr2
:= by
  simp[receiveAuthenticatedConfidential.post]
  intro le first
  grind[grind_mono]

grind_pattern[grind_mono] receiveAuthenticatedConfidential.post_le =>
tr1 ≤ tr2, receiveAuthenticatedConfidential.post sender receiver handle msg tr1

variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]


@[instance]
public
theorem receiveAuthenticatedConfidential.proof
  (sender receiver : Participant)
  (handle: Nat)
  : HoareTriple
    (receiveAuthenticatedConfidential sender receiver handle)
    (fun _ => True)
    (fun msg tr => receiveAuthenticatedConfidential.post sender receiver handle msg tr)
:= by
  apply HoareTriple.mk
  unfold receiveAuthenticatedConfidential
  -- getEntry
  step
  -- postcondition of getEntry
  obtain h_entry : getEntryExtended.post handle entry tr := by assumption
  obtain ⟨ proof_entry, h_entry ⟩ := h_entry
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  have entry_at_handle : tr.erase.at? handle = some entry := by
    simp[Trace.at?_eq_some_iff, ProofTrace.Part.erase] at h_entry
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  clear h_entry
  -- guard
  step
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : Trace.Invariant.Part.Invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    grind[Trace.at?_eq_some_iff, Trace.invariant_at, Trace.Invariant.Has.invariant_commutes]
  simp[Trace.Invariant.Part.Invariant] at entry_inv
  have : x = proof_entry.payload := by grind
  have : x.Invariant tr := by grind
  refine ⟨by grind, ?_,?_⟩
  . grind[CommunicationInvariants.authenticatedConfidential_mono]
  . intro h_nauth_comp
    subst x
    simp[authenticatedConfidentialMessageSentAt]
    grind[TracePart.Exec]


@[instance]
public
theorem receiveAuthenticatedConfidentialAttacker.proof
  (sender receiver : Participant)
  (handle comp_handle: Nat)
  : HoareTriple
    (receiveAuthenticatedConfidentialAttacker sender receiver handle comp_handle)
    (fun _ => True)
    (fun msg tr => receiveAuthenticatedConfidential.post sender receiver handle msg tr)
:= by
  apply HoareTriple.mk
  unfold receiveAuthenticatedConfidentialAttacker
  -- getEntry
  step
  rename_i p; clear p
  -- guard
  step
  -- getEntry
  step
  -- postcondition of getEntry
  obtain h_entry : getEntryExtended.post handle entry tr := by assumption
  obtain ⟨ proof_entry, h_entry ⟩ := h_entry
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  have entry_at_handle : tr.erase.at? handle = some entry := by
    simp[Trace.at?_eq_some_iff, ProofTrace.Part.erase] at h_entry
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  clear h_entry
  -- guard
  step
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : Trace.Invariant.Part.Invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    grind[Trace.at?_eq_some_iff, Trace.invariant_at, Trace.Invariant.Has.invariant_commutes]
  simp[Trace.Invariant.Part.Invariant] at entry_inv
  have : x = proof_entry.payload := by grind
  have : x.Invariant tr := by grind
  refine ⟨by grind, ?_,?_⟩
  . grind[CommunicationInvariants.authenticatedConfidential_mono]
  . intro h_nauth_comp
    subst x
    simp[authenticatedConfidentialMessageSentAt]
    grind[TracePart.Exec]


end Proof


section Reachability


@[expose]
public section

variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% Network]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]


def sendAuthenticatedConfidentialAttacker.transitionSystem: TransitionSystem where
  Input := Participant × Participant × Bytes × Nat
  -- knowledge of message and compromisation of sender
  PreCond input tr := input.snd.snd.fst.AttackerKnows tr
  step input := ⟨ _, sendAuthenticatedConfidentialAttacker input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd ⟩

def receiveAuthenticatedConfidentialAttacker.transitionSystem: TransitionSystem where
  Input := Participant × Participant × Nat × Nat
  -- compromisation of receiver
  PreCond _ _ := True -- participantConfidentialityCompromised tr input.snd.fst
  step input := ⟨ _, receiveAuthenticatedConfidentialAttacker input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd ⟩

def compromiseParticipantAuthentication.transitionSystem: TransitionSystem := .make compromiseParticipantAuthentication
def compromiseParticipantConfidentiality.transitionSystem: TransitionSystem := .make compromiseParticipantConfidentiality

end


section

variable
  [ExecTrace.Def]
  [ExecTrace has% Compromise]

omit [Bytes.Def]

-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipantAuthentication
public
theorem compromiseParticipantAuthentication.preservesReachability
  (config : TransitionSystem)
  [TransitionSystem.Has transitionSystem config]
  (participant : Participant)
  : (compromiseParticipantAuthentication participant).PreservesReachability config (fun _x => True) (fun i tr => participantAuthenticationCompromisedAt tr participant i) := by
  -- don't want a generic preservesReachability for appendEntry as it would require having appendEntry.transitionSystem in
  -- in the global transition system. Instead, do the proof manually.
  intro tr h_reach h_pre
  dsimp only[participantAuthenticationCompromisedAt]
  constructor
  . have := TransitionSystem.preservesReachability_step compromiseParticipantAuthentication.transitionSystem config participant tr h_reach (by trivial)
    exact this.1
  . simp only [compromiseParticipantAuthentication, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append_length]

-- could also prove postcondition if necessary
public
theorem compromiseParticipantConfidentiality.preservesReachability
  [Bytes.Def]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  (config : TransitionSystem)
  [TransitionSystem.Has transitionSystem config]
  (participant : Participant)
  : (compromiseParticipantConfidentiality participant).PreservesReachability config
    (fun _x => True)
    (fun _i _tr => True) -- participantConfidentialityCompromisedAt tr participant i)
  := by
    intro tr h_reach h_pre
    -- dsimp only[participantConfidentialityCompromisedAt]
    constructor
    . have := TransitionSystem.preservesReachability_step compromiseParticipantConfidentiality.transitionSystem config participant tr h_reach (by trivial)
      exact this.1
    . split
      -- failure case
      . trivial
      -- success case
      simp
      done
      -- dsimp only [compromiseParticipantConfidentiality, publishCompromisedMessages, tryPublishCompromisedMessage, appendEntry, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
      -- -- forIn block does not affect output
      -- -- sorry
      -- simp[Trace.append, Trace.at?, Trace.at, Trace.length, TraceEntryHas.proj_eq_some_iff_eq_inj]
      -- grind

public
theorem sendAuthenticatedConfidentialAttacker.preservesReachability
  [Bytes.Def]
  [ExecTrace.Has TracePart.Exec]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  [Trace.BaseAttackerKnows.Has TracePart.baseAttackerKnows]
  [Trace.BaseAttackerKnows has% Compromise]
  (config : TransitionSystem)
  [TransitionSystem.Has transitionSystem config]
  (sender receiver : Participant) (bytes : Bytes) (comp_handle: Nat)
  : (sendAuthenticatedConfidentialAttacker sender receiver bytes comp_handle).PreservesReachability config
    (fun tr => bytes.AttackerKnows tr)
    (fun i tr => authenticatedConfidentialMessageSentAt tr sender receiver bytes i) := by
  intro tr h_reach h_pre

  constructor
  . have := TransitionSystem.preservesReachability_step sendAuthenticatedConfidentialAttacker.transitionSystem config (sender, receiver, bytes, comp_handle) tr h_reach (by grind[sendAuthenticatedConfidentialAttacker.transitionSystem])
    exact this.1
  . simp only [sendAuthenticatedConfidentialAttacker, authenticatedConfidentialMessageSentAt, appendEntry, Traceful.run_bind, Traceful.run_mk]
    grind[Trace.at?_append_length]

public
theorem receiveAuthenticatedConfidentialAttacker.preservesReachability
  [Bytes.Def]
  [ExecTrace.Has TracePart.Exec]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (config : TransitionSystem)
  (sender receiver : Participant) (handle comp_handle: Nat)
  : (receiveAuthenticatedConfidentialAttacker sender receiver handle comp_handle).PreservesReachability config
    (fun _tr => True) -- participantConfidentialityCompromisedAt tr receiver comp_handle ∧ comp_handle.succ < tr.length)
    (fun _bytes _tr => True) -- bytes.AttackerKnows tr
  := by
    dsimp only [receiveAuthenticatedConfidentialAttacker, Traceful.PreservesReachability]
    intro tr h_reach h_pre

    apply Traceful.PreservesReachabilityFrom.bind
    . apply getEntryExtended.preservesReachability
    . assumption
    . trivial
    intro entry tr h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom.bind
    . apply guard_preservesReachability
    . assumption
    . grind
    intro _ tr h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom.bind
    . apply getEntryExtended.preservesReachability
    . assumption
    . trivial
    intro entry tr h_post h_reach h_le

    have sent_at : authenticatedConfidentialMessageSentAt tr entry.sender entry.receiver entry.payload handle := by
      simp[authenticatedConfidentialMessageSentAt]
      grind[TracePart.Exec]

    apply Traceful.PreservesReachabilityFrom.bind
    . apply guard_preservesReachability
    . assumption
    . grind
    intro _ tr h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom.bind
    . apply guard_preservesReachability
    . assumption
    . grind
    intro _ tr h_post h_reach h_le

    -- have : participantConfidentialityCompromisedAt tr receiver comp_handle := by
    --   grind[participantConfidentialityCompromised.mono]
    -- have : authenticatedConfidentialMessageSentAt tr sender receiver entry.payload handle := by
    --   grind[authenticatedConfidentialMessageSent.mono]
    -- have sent : authenticatedConfidentialMessageSent tr sender receiver entry.payload := by
    --   grind

    apply Traceful.PreservesReachabilityFrom.pure
    . assumption
    . trivial -- -- entry.payload.AttackerKnows tr, should follow from above
      -- apply authenticatedConfidentialMessageSent_participantCompromised_implies_AttackerKnows
      -- . refine ⟨comp_handle, ?_⟩
      --   constructor
      --   . assumption
      --   . constructor
      --     . grind
      --     . grind
      -- . exact sent
    done


variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% Network]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

-- analogous to LongTermKeys
@[expose]
public
def transitionSystem.internal (i:Fin 4) : TransitionSystem := match i with
  | 0 => compromiseParticipantAuthentication.transitionSystem
  | 1 => compromiseParticipantConfidentiality.transitionSystem
  | 2 => receiveAuthenticatedConfidentialAttacker.transitionSystem
  | 3 => sendAuthenticatedConfidentialAttacker.transitionSystem


@[expose]
public
def transitionSystem : TransitionSystem :=
  .combine transitionSystem.internal


-- required in order to use the individual configs directly
public instance: TransitionSystem.HasStep compromiseParticipantAuthentication.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 0) (.combine (transitionSystem.internal))
public instance: TransitionSystem.HasStep compromiseParticipantConfidentiality.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 1) (.combine (transitionSystem.internal))
public instance: TransitionSystem.HasStep receiveAuthenticatedConfidentialAttacker.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 2) (.combine (transitionSystem.internal))
public instance: TransitionSystem.HasStep sendAuthenticatedConfidentialAttacker.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 3) (.combine (transitionSystem.internal))


variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% Network]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def]
  [Trace.publishable_of_baseAttackerKnows.Proof]
  [Bytes.publishable_of_attackerKnows.Proof]

public instance: Trace.invariant_of_reachable.Part compromiseParticipantAuthentication.transitionSystem where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipantAuthentication.proof participant).pf
    unfold Triple at *
    unfold compromiseParticipantAuthentication.transitionSystem
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: Trace.invariant_of_reachable.Part compromiseParticipantConfidentiality.transitionSystem where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipantConfidentiality.proof participant).pf
    unfold Triple at *
    unfold compromiseParticipantConfidentiality.transitionSystem
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: Trace.invariant_of_reachable.Part receiveAuthenticatedConfidentialAttacker.transitionSystem where
  pf input := by
    have ⟨ sender, receiver, handle, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (receiveAuthenticatedConfidentialAttacker.proof sender receiver handle comp_handle).pf
    unfold Triple at *
    unfold receiveAuthenticatedConfidentialAttacker.transitionSystem
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind

public instance: Trace.invariant_of_reachable.Part sendAuthenticatedConfidentialAttacker.transitionSystem where
  pf input := by
    have ⟨ sender, receiver, payload, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (sendAuthenticatedConfidentialAttacker.proof sender receiver payload comp_handle).pf
    unfold Triple at *
    unfold sendAuthenticatedConfidentialAttacker.transitionSystem
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    intro tr attknows inv
    grind[Bytes.publishable_of_attackerKnows]

public instance: ∀ i, Trace.invariant_of_reachable.Part (transitionSystem.internal i)
  | 0 => inferInstanceAs <| Trace.invariant_of_reachable.Part compromiseParticipantAuthentication.transitionSystem
  | 1 => inferInstanceAs <| Trace.invariant_of_reachable.Part compromiseParticipantConfidentiality.transitionSystem
  | 2 => inferInstanceAs <| Trace.invariant_of_reachable.Part receiveAuthenticatedConfidentialAttacker.transitionSystem
  | 3 => inferInstanceAs <| Trace.invariant_of_reachable.Part sendAuthenticatedConfidentialAttacker.transitionSystem

public instance: Trace.invariant_of_reachable.Part (transitionSystem) := inferInstanceAs (Trace.invariant_of_reachable.Part (.combine transitionSystem.internal))

end


end Reachability

end DY.Communication.AuthenticatedConfidential
