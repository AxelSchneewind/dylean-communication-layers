module

public import DY.Trace
public import DY.Bytes
public import DY.Label.Basic
public import DY.Actions.PersistentLocalState
public import DY.Actions.Network
import all DY.Actions.Network
import DY.Meta.Step

import all DY.Trace.Invariant

public import DyleanExtensions
public import DyleanExtensions.Trace.Reachability
public import DyleanExtensions.Trace.Invariant
public import DyleanExtensions.Manipulation

import all DY.Trace.Manipulation

namespace DY.Communication.AuthenticatedConfidential

variable [Bytes.Def]

public section Execution

namespace Compromise

-- use with ProtocolEvent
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


def Event.participant (e : Event) : Participant := match e with
    | Event.Confidentiality participant => participant
    | Event.Authentication participant => participant
    | Event.MessageConfidentiality participant _ => participant
    -- | Event.MessageAuthentication participant _ => participant

abbrev TracePart.Exec := Event

instance : Repr Event where
  reprPrec e _ := match e with
        | Event.Confidentiality participant => "compromised authentication of " ++ participant
        | Event.Authentication participant => "compromised confidentiality of " ++ participant
        | Event.MessageConfidentiality _participant handle => "compromised confidentiality of message " ++ (repr handle)
        -- | Event.MessageAuthentication participant => "compromised confidentiality of " ++ participant


end Compromise


structure TransferInfo where
  confidentiality_nonce : Nat
  from_attacker : Bool
  deriving DecidableEq


structure TracePart.Exec where
  payload : Bytes
  sender : Participant
  receiver : Participant
  info : TransferInfo
  deriving DecidableEq

instance [Repr Bytes] : Repr TracePart.Exec where
  reprPrec e _ := "communication: " ++ (repr e.payload) ++ " (" ++ e.sender ++ " → " ++ e.receiver ++ ")"




variable [ExecTrace.Def]





section compromise
variable [ExecTrace has% Compromise]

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

def tryPublishMessage_SingleMessageCompromised
  [ExecTrace.Has TracePart.Exec] [ExecTrace has% Network]
  (participant : Participant) (confidentiality_nonce : Nat) (message_handle : Nat)  : Traceful Unit := do
      let optentry : Option AuthenticatedConfidential.TracePart.Exec ← getEntry? message_handle
      match optentry with
      | some msg_entry =>
        if msg_entry.receiver = participant ∧ msg_entry.info.confidentiality_nonce = confidentiality_nonce then
          let _ ← Network.sendMessage msg_entry.payload
          pure ()
        else
          pure ()
      | none => pure ()

-- if there is a message at the given handle that is compromised by the given compromise event, publish it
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
    | Compromise.Event.MessageConfidentiality participant nonce =>
        tryPublishMessage_SingleMessageCompromised participant nonce message_handle

def publishCompromisedMessages
  [ExecTrace.Has TracePart.Exec] [ExecTrace has% Network]
  (compromise_handle : Nat): Traceful Unit := do
  -- publish messages that have previously been sent
  for i in (0...compromise_handle).toList do
    tryPublishCompromisedMessage compromise_handle i
  pure ()

end compromise















def compromiseEntryAt?
  [ExecTrace.Def] [ExecTrace has% Compromise]
  (tr : ExecTrace) (i : Nat) : Option Compromise.Event := tr.at? i

def messageEntryAt?
  [ExecTrace.Def] [ExecTrace has% AuthenticatedConfidential]
  (tr : ExecTrace) (i : Nat) : Option TracePart.Exec := tr.at? i





@[expose]
public section compromise
variable [ExecTrace has% Compromise]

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

variable [ExecTrace.Has TracePart.Exec]

def singleMessageConfidentialityCompromisedAt
  (tr : ExecTrace) (participant : Participant) (nonce comp_handle : Nat) : Prop
    := tr.at? comp_handle = some (Compromise.Event.MessageConfidentiality participant nonce)

def singleMessageConfidentialityCompromised
  (tr : ExecTrace) (participant : Participant) (nonce : Nat) : Prop
    := ∃ comp_handle, singleMessageConfidentialityCompromisedAt tr participant nonce comp_handle






-- compromise
public section mono
omit [Bytes.Def] [ExecTrace.Has TracePart.Exec]
variable [ExecTrace has% Compromise]

@[grind_mono→]
theorem participantAuthenticationCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantAuthenticationCompromisedAt tr1 participant i → participantAuthenticationCompromisedAt tr2 participant i
  := by unfold participantAuthenticationCompromisedAt; grind

@[grind_mono→]
theorem participantAuthenticationCompromised.mono
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantAuthenticationCompromised tr1 participant → participantAuthenticationCompromised tr2 participant
    := by unfold participantAuthenticationCompromised; unfold participantAuthenticationCompromisedAt; grind

@[grind_mono→]
theorem participantConfidentialityCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantConfidentialityCompromisedAt tr1 participant i → participantConfidentialityCompromisedAt tr2 participant i
  := by unfold participantConfidentialityCompromisedAt; grind

@[grind_mono→]
theorem participantConfidentialityCompromised.mono
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantConfidentialityCompromised tr1 participant → participantConfidentialityCompromised tr2 participant
    := by unfold participantConfidentialityCompromised; unfold participantConfidentialityCompromisedAt; grind


@[grind_mono→]
theorem singleMessageConfidentialityCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (message_handle i : Nat)
  : tr1 ≤ tr2
    → singleMessageConfidentialityCompromisedAt tr1 participant message_handle i → singleMessageConfidentialityCompromisedAt tr2 participant message_handle i
  := by unfold singleMessageConfidentialityCompromisedAt; grind

@[grind_mono→]
theorem singleMessageConfidentialityCompromised.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (message_handle : Nat)
  : tr1 ≤ tr2
    → singleMessageConfidentialityCompromised tr1 participant message_handle → singleMessageConfidentialityCompromised tr2 participant message_handle
  := by
    unfold singleMessageConfidentialityCompromised
    intro h_le pre
    obtain ⟨i, pre⟩ := pre
    exists i
    grind[singleMessageConfidentialityCompromisedAt.mono]

end mono

end compromise


public section messaging
omit [Bytes.Def]
variable [ExecTrace.Has TracePart.Exec]

-- definitions like MessageSentAt from Network.lean
@[expose]
def authenticatedConfidentialMessageSentWithAt (tr : ExecTrace) (sender receiver : Participant) (payload : Bytes) (info : TransferInfo) (i : Nat) :=
  tr.at? i = some ({payload, sender, receiver, info} : TracePart.Exec)

@[expose]
def authenticatedConfidentialMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (payload : Bytes) (i : Nat) :=
  ∃ confidentiality_nonce, authenticatedConfidentialMessageSentWithAt tr sender receiver payload {confidentiality_nonce, from_attacker:=false} i

@[expose]
def authenticatedConfidentialMessageSentByAttackerAt (tr : ExecTrace) (sender receiver : Participant) (payload : Bytes) (i : Nat) :=
  ∃ confidentiality_nonce, tr.at? i = some ({payload, sender, receiver, info:={confidentiality_nonce, from_attacker:=true}} : TracePart.Exec)

@[expose]
def authenticatedConfidentialMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  ∃ i, authenticatedConfidentialMessageSentAt tr sender receiver bytes i

@[expose]
def authenticatedConfidentialMessageSentWith (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (info : TransferInfo) :=
  ∃ i, authenticatedConfidentialMessageSentWithAt tr sender receiver bytes info i

@[expose]
def authenticatedConfidentialMessageSentByAttacker (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  ∃ i, authenticatedConfidentialMessageSentByAttackerAt tr sender receiver bytes i


-- omit [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] in
-- theorem messageSentAt_iff_messageEntryAt?_eq_some
--   [Bytes.Def] [ExecTrace.Def] [ExecTrace has% AuthenticatedConfidential]
--   (sender receiver : Participant) (payload: Bytes) (i: Nat) (tr: ExecTrace)
--   : authenticatedConfidentialMessageSentAt tr sender receiver payload i ↔ ∃ confidentiality_nonce, ((messageEntryAt? tr i) = some {sender, receiver, payload, info:={confidentiality_nonce, from_attacker:=false} })
-- := by
--   dsimp only [authenticatedConfidentialMessageSentAt, messageEntryAt?]
--   grind
--
-- omit [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] in
-- theorem messageSentByAttackerAt_iff_messageEntryAt?_eq_some
--   [Bytes.Def] [ExecTrace.Def] [ExecTrace has% AuthenticatedConfidential]
--   (sender receiver : Participant) (payload: Bytes) (i: Nat) (tr: ExecTrace)
--   : authenticatedConfidentialMessageSentByAttackerAt tr sender receiver payload i ↔ ∃ confidentiality_nonce, ((messageEntryAt? tr i) = some {sender, receiver, payload, info:={confidentiality_nonce, from_attacker:=true}})
-- := by
--   dsimp only [authenticatedConfidentialMessageSentAt, messageEntryAt?]
--   grind




public section mono
variable [Bytes.Def] [ExecTrace.Has TracePart.Exec]

@[grind_mono→]
theorem authenticatedConfidentialMessageSentWithAt.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (info : TransferInfo) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentWithAt tr1 sender receiver bytes info i → authenticatedConfidentialMessageSentWithAt tr2 sender receiver bytes info i
  := by unfold authenticatedConfidentialMessageSentWithAt; grind[Trace.at?.mono]

@[grind_mono→]
theorem authenticatedConfidentialMessageSentAt.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
  := by unfold authenticatedConfidentialMessageSentAt authenticatedConfidentialMessageSentWithAt; grind[Trace.at?.mono]

@[grind_mono→]
theorem authenticatedConfidentialMessageSentByAttackerAt.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentByAttackerAt tr1 sender receiver bytes i → authenticatedConfidentialMessageSentByAttackerAt tr2 sender receiver bytes i
  := by unfold authenticatedConfidentialMessageSentByAttackerAt; grind[Trace.at?.mono]


@[grind_mono→]
theorem authenticatedConfidentialMessageSentWithAt.mono' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (info : TransferInfo) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentWithAt tr2 sender receiver bytes info i
    → i < tr1.length → authenticatedConfidentialMessageSentWithAt tr1 sender receiver bytes info i
  := by unfold authenticatedConfidentialMessageSentWithAt; grind[Trace.at?_eq_some_iff]

@[grind_mono→]
theorem authenticatedConfidentialMessageSentAt.mono' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i
  := by unfold authenticatedConfidentialMessageSentAt; grind[authenticatedConfidentialMessageSentWithAt.mono']

@[grind_mono→]
theorem authenticatedConfidentialMessageSentWith.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (info : TransferInfo)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentWith tr1 sender receiver bytes info → authenticatedConfidentialMessageSentWith tr2 sender receiver bytes info
  := by unfold authenticatedConfidentialMessageSentWith; grind[grind_mono]

@[grind_mono→]
theorem authenticatedConfidentialMessageSent.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSent tr1 sender receiver bytes → authenticatedConfidentialMessageSent tr2 sender receiver bytes
  := by unfold authenticatedConfidentialMessageSent; grind[grind_mono]

@[grind_mono→]
theorem authenticatedConfidentialMessageSentByAttacker.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2 → authenticatedConfidentialMessageSentByAttacker tr1 sender receiver bytes → authenticatedConfidentialMessageSentByAttacker tr2 sender receiver bytes
  := by unfold authenticatedConfidentialMessageSentByAttacker; grind[grind_mono]


end mono

end messaging














@[expose]
public section compromise
variable [ExecTrace has% AuthenticatedConfidential]
         [ExecTrace has% Compromise]


def messageConfidentialityCompromisedAt
  (tr : ExecTrace) (receiver: Participant) (msg_handle comp_handle : Nat) : Prop
    := ∃ sender bytes info, authenticatedConfidentialMessageSentWithAt tr sender receiver bytes info msg_handle ∧
        ((participantConfidentialityCompromisedAt tr receiver comp_handle
        ∨ singleMessageConfidentialityCompromisedAt tr receiver info.confidentiality_nonce comp_handle
        ∨ info.from_attacker))

def messageConfidentialityCompromised
  (tr : ExecTrace) (receiver: Participant) (msg_handle : Nat) : Prop
    := ∃ sender bytes info, authenticatedConfidentialMessageSentWithAt tr sender receiver bytes info msg_handle ∧
        ((participantConfidentialityCompromised tr receiver
        ∨ singleMessageConfidentialityCompromised tr receiver info.confidentiality_nonce
        ∨ info.from_attacker))



public section mono
omit [Bytes.Def] [ExecTrace.Has TracePart.Exec]

@[grind_mono→]
theorem messageConfidentialityCompromisedAt.mono
    [Bytes.Def] [ExecTrace.Has TracePart.Exec]
    (tr1 tr2 : ExecTrace) (receiver: Participant) (message_handle comp_handle : Nat)
  : tr1 ≤ tr2
    → messageConfidentialityCompromisedAt tr1 receiver message_handle comp_handle → messageConfidentialityCompromisedAt tr2 receiver message_handle comp_handle
  := by unfold messageConfidentialityCompromisedAt; grind[grind_mono]

@[grind_mono→]
theorem messageConfidentialityCompromised.mono
    [Bytes.Def] [ExecTrace.Has TracePart.Exec]
  (tr1 tr2 : ExecTrace) (receiver: Participant) (message_handle : Nat) :
    tr1 ≤ tr2 → messageConfidentialityCompromised tr1 receiver message_handle → messageConfidentialityCompromised tr2 receiver message_handle
    := by unfold messageConfidentialityCompromised; grind[grind_mono]

end mono

end compromise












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

end Compromise






-- Differs from authenticated
public
def TracePart.baseAttackerKnows [ExecTrace.Def] [ExecTrace has% Compromise] [ExecTrace.Has TracePart.Exec]: Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows tr entry msg := entry.payload = msg ∧
  -- BETTER: if attacker knowledge theorem was weaker
      ((participantConfidentialityCompromised tr entry.receiver
      ∨ singleMessageConfidentialityCompromised tr entry.receiver entry.info.confidentiality_nonce
      ∨ entry.info.from_attacker))

public
def Compromise.TracePart.baseAttackerKnows [ExecTrace.Def] : Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows _tr _entry _msg := False




namespace Compromise

omit [Bytes.Def]



@[grind .]
public
theorem confidentialityCompromisedAt_from_ExecTrace
  [ExecTrace.Def] [ExecTrace has% Compromise]
  (participant : Participant) (comp_handle : Nat) (tr : ExecTrace) :
  (tr.at? comp_handle = some (Compromise.Event.Confidentiality participant))
  ↔ participantConfidentialityCompromisedAt tr participant comp_handle
  := by
    simp[participantConfidentialityCompromisedAt]
    done

@[grind .]
public
theorem confidentialityCompromisedAt_from_ProofTrace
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
public
theorem messageConfidentialityCompromisedAt_from_ExecTrace
  [Bytes.Def]
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ExecTrace has% AuthenticatedConfidential]
  (message_handle comp_handle : Nat) (entry : AuthenticatedConfidential.TracePart.Exec) (tr : ExecTrace)
  (msg_at?_x :  tr.at? message_handle = some entry)
  (h_at?_x :
    tr.at? comp_handle = some (Compromise.Event.Confidentiality entry.receiver) ∨
    tr.at? comp_handle = some (Compromise.Event.MessageConfidentiality entry.receiver entry.info.confidentiality_nonce)
  )
  : messageConfidentialityCompromisedAt tr entry.receiver message_handle comp_handle
  := by
    simp[messageConfidentialityCompromisedAt]
    refine ⟨entry.sender, entry.payload, entry.info, ?_ ⟩
    constructor
    . simp[authenticatedConfidentialMessageSentWithAt]
      exact msg_at?_x
    simp[participantConfidentialityCompromisedAt, singleMessageConfidentialityCompromisedAt]
    grind

@[grind .]
public
theorem messageConfidentialityCompromisedAt_from_ProofTrace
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
    tr.at? comp_handle = some (Compromise.Event.MessageConfidentiality entry.receiver entry.info.confidentiality_nonce) ∨
    entry.info.from_attacker
  )
  : messageConfidentialityCompromisedAt tr.erase entry.receiver message_handle comp_handle
  := by
    simp[messageConfidentialityCompromisedAt]
    refine ⟨entry.sender, entry.payload, entry.info, ?_, ?_ ⟩
    . simp[Trace.at?_eq_some_iff] at msg_at?_x
      simp[authenticatedConfidentialMessageSentWithAt, Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
      exact msg_at?_x
    . obtain l | r | a := h_at?_x
      . left
        simp[Trace.at?_eq_some_iff] at l
        simp[participantConfidentialityCompromisedAt, Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
        grind
      . right; left
        simp[Trace.at?_eq_some_iff] at r
        simp[singleMessageConfidentialityCompromisedAt, Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
        let ⟨h, r⟩ := r
        exists h
      . right; right;
        grind
    done

@[grind .]
public
theorem authenticationCompromisedAt_from_ProofTrace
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
public
theorem authenticationConfidentialMessageSentAt_from_ExecTrace
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]
  (sender receiver : Participant) (payload: Bytes) (msg_handle : Nat) (tr : ExecTrace) :
  (∃ (confidentiality_nonce:Nat),
  (tr.at? msg_handle = some ({sender, receiver, payload, info:={confidentiality_nonce, from_attacker:=false}} : TracePart.Exec)))
   ↔ authenticatedConfidentialMessageSentAt tr sender receiver payload msg_handle
  := by
    simp[authenticatedConfidentialMessageSentAt, authenticatedConfidentialMessageSentWithAt]
    done

@[grind .]
public
theorem authenticationConfidentialMessageSentAt_from_ProofTrace
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Part TracePart.Exec TracePart.Proof]
  (sender receiver : Participant) (payload: Bytes) (msg_handle : Nat) (tr : ProofTrace) :
  (∃ (confidentiality_nonce:Nat),
  (tr.at? msg_handle = some ({sender, receiver, payload, info:={confidentiality_nonce, from_attacker:=false}} : TracePart.Proof)))
   ↔ authenticatedConfidentialMessageSentAt tr.erase sender receiver payload msg_handle
  := by
    simp[authenticatedConfidentialMessageSentAt, authenticatedConfidentialMessageSentWithAt]
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    done

@[grind .]
public
theorem authenticationConfidentialMessageSentByAttackerAt_from_ExecTrace
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]
  (sender receiver : Participant) (payload: Bytes) (msg_handle : Nat) (tr : ExecTrace) :
  (∃ (confidentiality_nonce:Nat),
  (tr.at? msg_handle = some ({sender, receiver, payload, info:={confidentiality_nonce, from_attacker:=true}} : TracePart.Exec)))
   ↔ authenticatedConfidentialMessageSentByAttackerAt tr sender receiver payload msg_handle
  := by
    simp[authenticatedConfidentialMessageSentByAttackerAt]
    done

@[grind .]
public
theorem authenticationConfidentialMessageSentByAttackerAt_from_ProofTrace
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Part TracePart.Exec TracePart.Proof]
  (sender receiver : Participant) (payload: Bytes) (msg_handle : Nat) (tr : ProofTrace) :
  (∃ (confidentiality_nonce:Nat),
  (tr.at? msg_handle = some ({sender, receiver, payload, info:={confidentiality_nonce, from_attacker:=true}} : TracePart.Proof)))
   ↔ authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver payload msg_handle
  := by
    simp[authenticatedConfidentialMessageSentByAttackerAt]
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    done



-- now provable
@[grind .]
public
theorem attackerKnows_of_compromised_then_MessageSentAt
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace.Has Compromise.TracePart.Exec]
  [Trace.BaseAttackerKnows.Def]
  [Trace.BaseAttackerKnows.Has TracePart.baseAttackerKnows]
  [Bytes.AttackerKnows.Def]
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (msg_handle comp_handle : Nat) (h : comp_handle < msg_handle)
  : messageConfidentialityCompromisedAt tr receiver msg_handle comp_handle
    → authenticatedConfidentialMessageSentAt tr sender receiver bytes msg_handle
    → bytes.AttackerKnows tr
  := by
    intro comp sent
    simp[messageConfidentialityCompromisedAt] at comp
    obtain ⟨sender, bytes, info, comp⟩ := comp
    simp[authenticatedConfidentialMessageSentAt] at sent
    obtain ⟨conf_nonce, sent⟩ := sent
    apply Bytes.AttackerKnows.of_base
    apply Trace.BaseAttackerKnows.intro TracePart.baseAttackerKnows tr
    . exact sent
    . simp[TracePart.baseAttackerKnows]
      have : info.from_attacker = false := by grind[authenticatedConfidentialMessageSentWithAt]
      simp[this] at comp
      obtain ⟨sent, p | n ⟩ := comp
      . left;
        suffices participantConfidentialityCompromisedAt (tr.prefix msg_handle) receiver comp_handle by
          simp[participantConfidentialityCompromised]
          simp[participantConfidentialityCompromisedAt] at this
          exists comp_handle
          grind[Trace.le_append]
        -- simp[authenticatedConfidentialMessageSentWithAt] at sent
        simp[participantConfidentialityCompromised, participantConfidentialityCompromisedAt]
        simp[participantConfidentialityCompromisedAt] at p
        grind[Trace.at?]
      . right
        simp[singleMessageConfidentialityCompromised]
        exists comp_handle
        apply singleMessageConfidentialityCompromisedAt.mono (tr.prefix msg_handle) _
        . grind[Trace.le_append]
        . have : conf_nonce = info.confidentiality_nonce := by grind[authenticatedConfidentialMessageSentWithAt]
          simp[singleMessageConfidentialityCompromisedAt]
          simp[singleMessageConfidentialityCompromisedAt] at n
          grind[Trace.at?]

-- PROBLEM: cannot argue that compromise implies publication of messages, hence messageSent is required as prerequisite
@[grind .]
public
theorem attackerKnows_of_MessageSentAt_then_compromised
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace.Has Network.TracePart.Exec]
  [ExecTrace.Has Compromise.TracePart.Exec]
  [Trace.BaseAttackerKnows.Def]
  [Trace.BaseAttackerKnows.Has Network.TracePart.baseAttackerKnows]
  [Bytes.AttackerKnows.Def]
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (msg_handle comp_handle : Nat) (h : msg_handle < comp_handle)
  : messageConfidentialityCompromisedAt tr receiver msg_handle comp_handle
    → authenticatedConfidentialMessageSentAt (tr.prefix comp_handle) sender receiver bytes msg_handle
    → tr.MessageSent bytes
    → bytes.AttackerKnows tr
  := by
    intro comp sent published
    simp[authenticatedConfidentialMessageSentAt] at sent
    simp[messageConfidentialityCompromisedAt] at comp
    simp[Trace.MessageSent] at published
    obtain ⟨conf_nonce, sent⟩ := sent
    obtain ⟨pub_handle, published⟩ := published
    obtain ⟨msg_entry, comp⟩ := comp
    apply Trace.attackerKnows_of_messageSentAt tr bytes pub_handle published

-- now provable
@[grind .]
public
theorem attackerKnows_of_MessageSentByAttackerAt
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace.Has Compromise.TracePart.Exec]
  [Trace.BaseAttackerKnows.Def]
  [Trace.BaseAttackerKnows.Has TracePart.baseAttackerKnows]
  [Bytes.AttackerKnows.Def]
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (msg_handle : Nat) (h : msg_handle < tr.length)
  : authenticatedConfidentialMessageSentByAttackerAt tr sender receiver bytes msg_handle
    → bytes.AttackerKnows tr
  := by
    intro sent
    simp[authenticatedConfidentialMessageSentByAttackerAt] at sent
    obtain ⟨conf_nonce, sent⟩ := sent

    apply Bytes.AttackerKnows.of_base
    apply Trace.BaseAttackerKnows.intro TracePart.baseAttackerKnows
    . exact sent
    . simp[TracePart.baseAttackerKnows]
      done


end Proof



public section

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
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Proof) (h_at?_x : tr.at? x = some entry) : tr.erase.at? x = some entry
  := by
    apply entry_at_implies_erase_entry_at_generic (ExecT:=TracePart.Exec) (inst:=ProofTrace.Part.default TracePart.Exec) (by grind)
    grind

omit [Bytes.Def] in
@[grind .]
theorem Compromise.entry_at_implies_erase_entry_at
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ProofTrace.Def] [ProofTrace.Has TracePart.Exec]
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Proof) (h_at?_x : tr.at? x = some entry) : tr.erase.at? x = some entry
  := by
    apply entry_at_implies_erase_entry_at_generic (ExecT:=TracePart.Exec) (inst:=ProofTrace.Part.default TracePart.Exec) (by grind)
    grind[ProofTrace.Part.erase]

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

end
