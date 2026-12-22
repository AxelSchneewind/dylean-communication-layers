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

variable [BytesFunctor]

section Execution

namespace Compromise

public
inductive Event where
  -- all past and future messages of/to participant affected
  | Confidentiality (participant: Participant)
  | Authentication (participant: Participant)
  -- one specific message affected
  | MessageConfidentiality (participant: Participant) (handle : Nat)
  -- | MessageAuthentication (participant: Participant) (handle : Nat)
  -- cases for individual messages (see PersistentLocalState)
  -- compromise events for forward-secrecy/missing forward-secrecy
  deriving DecidableEq


public
def Event.participant (e : Event) := match e with
    | Event.Confidentiality participant => participant
    | Event.Authentication participant => participant
    | Event.MessageConfidentiality participant _ => participant
    -- | Event.MessageAuthentication participant _ => participant

public
abbrev ExecEntryT := Event

public
instance : Repr ExecEntryT where
  reprPrec e _ := match e with
        | Event.Confidentiality participant => "compromised authentication of " ++ participant
        | Event.Authentication participant => "compromised confidentiality of " ++ participant
        | Event.MessageConfidentiality participant handle => "compromised confidentiality of message " ++ (repr handle) ++ " to " ++ participant
        -- | Event.MessageAuthentication participant => "compromised confidentiality of " ++ participant


end Compromise




public
structure ExecEntryT where
  payload : Bytes
  sender : Participant
  receiver : Participant
  deriving DecidableEq






section compromise

variable [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]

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

omit [ExecTraceTypes.Has Compromise.ExecEntryT]

-- if there is a message at the given handle that is compromised by the given compromise event, publish it

public
def tryPublishMessage_ParticipantCompromised
  [ExecTraceTypes.Has ExecEntryT] [ExecTraceTypes.Has Network.ExecEntryT]
  (participant : Participant) (message_handle : Nat)  : Traceful Unit := do
  -- publish all past messages to participant
  let optentry : Option AuthenticatedConfidential.ExecEntryT ← getEntry? message_handle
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
  [ExecTraceTypes.Has ExecEntryT] [ExecTraceTypes.Has Network.ExecEntryT]
  (participant : Participant) (message_handle : Nat)  : Traceful Unit := do
      let optentry : Option AuthenticatedConfidential.ExecEntryT ← getEntry? message_handle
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
  [ExecTraceTypes.Has ExecEntryT] [ExecTraceTypes.Has Network.ExecEntryT]
  (compromise_handle message_handle : Nat) : Traceful Unit := do
    let comp_entry : Compromise.ExecEntryT ← getEntryExtended compromise_handle
    match comp_entry with
    -- does not do anything
    | Compromise.Event.Authentication _ => pure ()

    -- publish all past messages to participant
    | Compromise.Event.Confidentiality _ =>
      tryPublishMessage_ParticipantCompromised comp_entry.participant message_handle

    -- publish single message to participant
    | Compromise.Event.MessageConfidentiality _ comp_message_handle =>
      if comp_message_handle = message_handle then
        tryPublishMessage_SingleMessageCompromised comp_entry.participant message_handle
      else
        pure ()


public
def publishCompromisedMessages
  [ExecTraceTypes.Has ExecEntryT] [ExecTraceTypes.Has Network.ExecEntryT]
  (compromise_handle : Nat): Traceful Unit := do
  -- publish messages that have previously been sent
  for i in (0...compromise_handle).toList do
    tryPublishCompromisedMessage compromise_handle i
  pure ()

public
def compromiseParticipantConfidentiality
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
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
  [ExecTraceTypes.Has ExecEntryT]
  (tr : ExecTrace) (msg_handle comp_handle : Nat) : Prop
    := ∃ (entry: ExecEntryT),
      (tr.at? msg_handle) = some entry ∧ tr.at? comp_handle = some (Compromise.Event.MessageConfidentiality entry.receiver msg_handle)

@[expose]
public
def singleMessageConfidentialityCompromised
  [ExecTraceTypes.Has ExecEntryT]
  (tr : ExecTrace) (msg_handle : Nat) : Prop
    := ∃ comp_handle, singleMessageConfidentialityCompromisedAt tr msg_handle comp_handle

@[expose]
public
def messageConfidentialityCompromisedAt
  [ExecTraceTypes.Has ExecEntryT]
  (tr : ExecTrace) (msg_handle comp_handle : Nat) : Prop
    := ∃ (entry: ExecEntryT),
      (tr.at? msg_handle) = some entry
      ∧ (participantConfidentialityCompromisedAt tr entry.receiver comp_handle
        ∨ singleMessageConfidentialityCompromisedAt tr msg_handle comp_handle)

@[expose]
public
def messageConfidentialityCompromised
  [ExecTraceTypes.Has ExecEntryT]
  (tr : ExecTrace) (msg_handle : Nat) : Prop
    := ∃ (entry: ExecEntryT),
      (tr.at? msg_handle) = some entry
      ∧ (participantConfidentialityCompromised tr entry.receiver
        ∨ singleMessageConfidentialityCompromised tr msg_handle)

end compromise


public
instance [Repr Bytes] : Repr ExecEntryT where
  reprPrec e _ := "communication: " ++ (repr e.payload) ++ " (" ++ e.sender ++ " → " ++ e.receiver ++ ")"


variable [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT]

public
def sendAuthenticatedConfidential (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: ExecEntryT)
  appendEntry entry

public
def receiveAuthenticatedConfidential (sender receiver : Participant) (handle: Nat): Traceful Bytes := do
  let entry: ExecEntryT ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload


-- Attacker functions
public
def sendAuthenticatedConfidentialAttacker [ExecTraceTypes.Has Compromise.ExecEntryT]
  (sender receiver : Participant) (msg: Bytes) (comp_handle: Nat): Traceful Nat := do
  let comp_entry: Compromise.ExecEntryT ← getEntryExtended comp_handle
  guard (comp_entry.participant = sender)
  let entry := ({sender, receiver, payload:=msg}: ExecEntryT)
  appendEntry entry

public
def receiveAuthenticatedConfidentialAttacker [ExecTraceTypes.Has Compromise.ExecEntryT]
  (sender receiver : Participant) (handle comp_handle: Nat): Traceful Bytes := do
  let comp_entry: Compromise.ExecEntryT ← getEntryExtended comp_handle
  guard (comp_entry.participant = receiver)
  let entry: ExecEntryT ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload


-- definitions like MessageSentAt from Network.lean
@[expose, grind]
public
def authenticatedConfidentialMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat) :=
  tr.at? i = some (ExecEntryT.mk bytes sender receiver)

@[expose, simp, grind]
public
def authenticatedConfidentialMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  ∃ i, authenticatedConfidentialMessageSentAt tr sender receiver bytes i

public
theorem authenticatedConfidentialMessageSentAt_le (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i
    → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
  := by
    unfold authenticatedConfidentialMessageSentAt
    grind[Trace.at?_le]

grind_pattern [grind_later] authenticatedConfidentialMessageSentAt_le =>
tr1 ≤ tr2, authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i


public
theorem authenticatedConfidentialMessageSentAt_le' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length
    → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i
  := by
      unfold authenticatedConfidentialMessageSentAt
      grind[Trace.at?_eq_some]

grind_pattern [grind_later] authenticatedConfidentialMessageSentAt_le' =>
tr1 ≤ tr2, i < tr1.length, authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i

public
theorem authenticatedConfidentialMessageSent_le (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2
    → authenticatedConfidentialMessageSent tr1 sender receiver bytes
    → authenticatedConfidentialMessageSent tr2 sender receiver bytes
  := by
    unfold authenticatedConfidentialMessageSent
    have := authenticatedConfidentialMessageSentAt_le tr1 tr2 sender receiver bytes
    grind[authenticatedConfidentialMessageSentAt_le]

grind_pattern [grind_later] authenticatedConfidentialMessageSent_le =>
tr1 ≤ tr2, authenticatedConfidentialMessageSent tr1 sender receiver bytes

variable [ExecTraceTypes.Has Compromise.ExecEntryT]
omit [BytesFunctor]


public
theorem participantAuthenticationCompromisedAt_le
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantAuthenticationCompromisedAt tr1 participant i → participantAuthenticationCompromisedAt tr2 participant i
  := by
    unfold participantAuthenticationCompromisedAt
    grind

grind_pattern [grind_later] participantAuthenticationCompromisedAt_le =>
tr1 ≤ tr2, participantAuthenticationCompromisedAt tr1 participant i

public
theorem participantAuthenticationCompromised_le
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantAuthenticationCompromised tr1 participant → participantAuthenticationCompromised tr2 participant
    := by
      unfold participantAuthenticationCompromised
      unfold participantAuthenticationCompromisedAt
      grind

grind_pattern [grind_later] participantAuthenticationCompromised_le =>
tr1 ≤ tr2, participantAuthenticationCompromised tr1 participant

public
theorem participantConfidentialityCompromisedAt_le
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantConfidentialityCompromisedAt tr1 participant i → participantConfidentialityCompromisedAt tr2 participant i
  := by
    unfold participantConfidentialityCompromisedAt
    grind

grind_pattern [grind_later] participantConfidentialityCompromisedAt_le =>
tr1 ≤ tr2, participantConfidentialityCompromisedAt tr1 participant i

public
theorem participantConfidentialityCompromised_le
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantConfidentialityCompromised tr1 participant → participantConfidentialityCompromised tr2 participant
    := by
      unfold participantConfidentialityCompromised
      unfold participantConfidentialityCompromisedAt
      grind

grind_pattern [grind_later] participantConfidentialityCompromised_le =>
tr1 ≤ tr2, participantConfidentialityCompromised tr1 participant

public
theorem singleMessageConfidentialityCompromisedAt_le
    [BytesFunctor]
    [ExecTraceTypes.Has ExecEntryT]
    (tr1 tr2 : ExecTrace) (message_handle i : Nat)
  : tr1 ≤ tr2
    → singleMessageConfidentialityCompromisedAt tr1 message_handle i → singleMessageConfidentialityCompromisedAt tr2 message_handle i
  := by
    unfold singleMessageConfidentialityCompromisedAt
    grind

grind_pattern [grind_later] singleMessageConfidentialityCompromisedAt_le =>
tr1 ≤ tr2, singleMessageConfidentialityCompromisedAt tr1 message_handle i

public
theorem singleMessageConfidentialityCompromised_le
    [BytesFunctor]
    [ExecTraceTypes.Has ExecEntryT]
    (tr1 tr2 : ExecTrace) (message_handle : Nat)
  : tr1 ≤ tr2
    → singleMessageConfidentialityCompromised tr1 message_handle → singleMessageConfidentialityCompromised tr2 message_handle
  := by
    unfold singleMessageConfidentialityCompromised
    intro h_le pre
    obtain ⟨i, pre⟩ := pre
    refine ⟨i, ?_⟩
    grind[singleMessageConfidentialityCompromisedAt_le]

grind_pattern [grind_later] singleMessageConfidentialityCompromised_le =>
tr1 ≤ tr2, singleMessageConfidentialityCompromised tr1 message_handle

public
theorem messageConfidentialityCompromisedAt_le
    [BytesFunctor]
    [ExecTraceTypes.Has ExecEntryT]
    (tr1 tr2 : ExecTrace) (message_handle i : Nat)
  : tr1 ≤ tr2
    → messageConfidentialityCompromisedAt tr1 message_handle i → messageConfidentialityCompromisedAt tr2 message_handle i
  := by
    unfold messageConfidentialityCompromisedAt
    grind[participantConfidentialityCompromisedAt_le, singleMessageConfidentialityCompromisedAt_le]

grind_pattern [grind_later] messageConfidentialityCompromisedAt_le =>
tr1 ≤ tr2, messageConfidentialityCompromisedAt tr1 message_handle i

public
theorem messageConfidentialityCompromised_le
    [BytesFunctor]
    [ExecTraceTypes.Has ExecEntryT]
  (tr1 tr2 : ExecTrace) (message_handle : Nat) :
    tr1 ≤ tr2 → messageConfidentialityCompromised tr1 message_handle → messageConfidentialityCompromised tr2 message_handle
    := by
      unfold messageConfidentialityCompromised
      intro h_le pre
      obtain ⟨i, pre⟩ := pre
      refine ⟨i, ?_⟩
      grind[singleMessageConfidentialityCompromised_le, participantConfidentialityCompromised_le]

grind_pattern [grind_later] messageConfidentialityCompromised_le =>
tr1 ≤ tr2, messageConfidentialityCompromised tr1 message_handle









-- Differs from authenticated
public
def baseAttackerKnowledge [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT] [ExecTraceTypes.Has ExecEntryT]: SubBaseAttackerKnowledge ExecEntryT where
  attackerKnows tr entry msg := entry.payload = msg ∧ (messageConfidentialityCompromised tr tr.length)

public
def Compromise.baseAttackerKnowledge /-[ExecTraceTypes] [ExecTraceTypes.Has AuthenticatedConfidential.ExecEntryT] [ExecTraceTypes.Has Compromise.ExecEntryT]-/: SubBaseAttackerKnowledge ExecEntryT where
  attackerKnows _tr _entry _msg := False




end Execution

section Proof


public
abbrev ProofEntryT := ExecEntryT

public
instance: ErasableProofEntry ExecEntryT ProofEntryT := ErasableProofEntry.default ExecEntryT

public
instance: ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT where



namespace Compromise

public
abbrev ProofEntryT := Event

public
instance: ErasableProofEntry ExecEntryT ProofEntryT := ErasableProofEntry.default ExecEntryT

public
instance: ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT where

public
instance
  [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes]
  : SubTraceInvariant ProofEntryT
where
  invariant tr entry := True -- participantConfidentialityCompromised tr.erase entry.participant







omit [BytesFunctor]

@[grind .]
theorem confidentialityCompromisedAtFromProofTrace
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes]
  [ProofTraceTypes.Has Compromise.ExecEntryT]
  [ErasableProofEntry Compromise.ExecEntryT Compromise.ProofEntryT]
  (participant : Participant) (comp_handle : Nat) (tr : ProofTrace)
  (h_at?_x : tr.at? comp_handle = some (Compromise.Event.Confidentiality participant))
  : participantConfidentialityCompromisedAt tr.erase participant comp_handle
  := by
    simp[participantConfidentialityCompromisedAt]
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind

@[grind .]
theorem messageConfidentialityCompromisedAtFromProofTrace
  [BytesFunctor]
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has AuthenticatedConfidential.ExecEntryT]
  [ProofTraceTypes]
  [ProofTraceTypes.Has AuthenticatedConfidential.ProofEntryT]
  [ProofTraceTypes.Has Compromise.ExecEntryT]
  [ErasableProofEntry Compromise.ExecEntryT Compromise.ProofEntryT]
  (message_handle comp_handle : Nat) (entry : AuthenticatedConfidential.ExecEntryT) (tr : ProofTrace)
  (msg_at?_x : tr.at? message_handle = some entry)
  (h_at?_x :
    tr.at? comp_handle = some (Compromise.Event.Confidentiality entry.receiver) ∨
    tr.at? comp_handle = some (Compromise.Event.MessageConfidentiality entry.receiver message_handle)
  )
  : messageConfidentialityCompromisedAt tr.erase message_handle comp_handle
  := by
    simp[messageConfidentialityCompromisedAt]
    refine ⟨entry, ?_, ?_ ⟩
    . simp[Trace.at?_eq_some] at msg_at?_x
      simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
      grind
    . obtain l | r := h_at?_x
      . left
        simp[Trace.at?_eq_some] at l
        simp[participantConfidentialityCompromisedAt, Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
        grind
      . right
        simp[Trace.at?_eq_some] at r
        simp[singleMessageConfidentialityCompromisedAt, Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
        refine ⟨entry, ?_,?_⟩
        . simp[Trace.at?_eq_some] at msg_at?_x
          grind
        grind

@[grind .]
theorem authenticationCompromisedAtFromProofTrace
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes]
  [ProofTraceTypes.Has Compromise.ExecEntryT]
  [ErasableProofEntry Compromise.ExecEntryT Compromise.ProofEntryT]
  (participant : Participant) (comp_handle : Nat) (tr : ProofTrace)
  (h_at?_x : tr.at? comp_handle = some (Compromise.Event.Authentication participant))
  : participantAuthenticationCompromisedAt tr.erase participant comp_handle
  := by
    simp[participantAuthenticationCompromisedAt]
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind

end Compromise


public
class CommunicationInvariants [BytesFunctor] [ExecTraceTypes] [ProofTraceTypes] where
  authenticatedConfidential : ProofTrace → Participant → Participant → Bytes → Prop

  authenticatedConfidential_later : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → authenticatedConfidential tr1 sender receiver payload →
    authenticatedConfidential tr2 sender receiver payload

grind_pattern [grind_later] CommunicationInvariants.authenticatedConfidential_later =>
tr1 ≤ tr2, CommunicationInvariants.authenticatedConfidential tr1 sender receiver payload


-- Label to represent compromising a participants communication.
-- If this label is corrupt, all messages sent to this participant
-- can be read.
public
def ConfidentialCommunicationLabel
  [ExecTraceTypes]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  (msg_handle : Nat) : Label := {
  isCorrupt tr := messageConfidentialityCompromised tr msg_handle
  isCorruptLater tr1 tr2 := messageConfidentialityCompromised_le tr1 tr2 msg_handle
}

-- entry invariant
public
instance
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes] [BytesInvariants]
  [CommunicationInvariants]
  : SubTraceInvariant ProofEntryT
where
  invariant tr entry :=
      entry.payload.Publishable tr
    ∨ (entry.payload.KnowableBy (ConfidentialCommunicationLabel tr.length) tr
      ∧ (CommunicationInvariants.authenticatedConfidential tr entry.sender entry.receiver entry.payload))

theorem SubTraceInvariant_le
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes] [BytesInvariants]
  [CommunicationInvariants]
  (tr1 tr2 : ProofTrace) (entry : ProofEntryT)
: tr1 ≤ tr2 → SubTraceInvariant.invariant tr1 entry → SubTraceInvariant.invariant tr2 entry
:= by
  sorry

theorem SubTraceInvariant_prefix_le
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes] [BytesInvariants]
  [CommunicationInvariants]
  (tr1 tr2 : ProofTrace) (n : Nat) (entry : ProofEntryT)
: tr1 ≤ tr2 → SubTraceInvariant.invariant (tr1.prefix n) entry → SubTraceInvariant.invariant (tr2.prefix n) entry
:= by
  sorry

grind_pattern[grind_later] SubTraceInvariant_le =>
tr1 ≤ tr2, SubTraceInvariant.invariant tr1 entry

grind_pattern[grind_later] SubTraceInvariant_prefix_le =>
tr1 ≤ tr2, SubTraceInvariant.invariant (tr1.prefix n) entry



-- if attacker learns bytes from entry,
-- then the bytes must be publishable
public
instance baseAttackerKnowledgeTheorem
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [CommunicationInvariants]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [TraceInvariant.Has ProofEntryT]:
  SubBaseAttackerKnowledgeTheorem ProofEntryT baseAttackerKnowledge
where
  pf trBefore entry b := by
    intro invBefore attackerKnows
    simp [SubTraceInvariant.invariant] at invBefore
    simp [baseAttackerKnowledge, ErasableProofEntry.erase] at attackerKnows
    let ⟨ b_eq_entry, comp ⟩ := attackerKnows
    unfold Bytes.Publishable
    constructor
    . grind
    . unfold Label.canFlow
      intro tr h_le _
      subst b
      simp at attackerKnows
      have : (ConfidentialCommunicationLabel trBefore.length).isCorrupt tr := by
        simp[ConfidentialCommunicationLabel]
        grind[messageConfidentialityCompromised_le]
      obtain ⟨ pub, invBefore ⟩ := invBefore
      . grind
      . have : (entry.payload.label trBefore).canFlow (ConfidentialCommunicationLabel trBefore.length) tr := by grind
        grind[Label.canFlow]
      done

public
instance Compromise.baseAttackerKnowledgeTheorem
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [CommunicationInvariants]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [TraceInvariant.Has ProofEntryT]:
  SubBaseAttackerKnowledgeTheorem Compromise.ProofEntryT Compromise.baseAttackerKnowledge
where
  pf trBefore entry b := by
    intro inv knows
    trivial


@[instance]
theorem compromiseParticipantAuthentication.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  (participant: Participant)
  : HoareTriple (compromiseParticipantAuthentication participant) (fun _ => True) (fun _ tr => participantAuthenticationCompromised tr.erase participant )
:= by
  unfold compromiseParticipantAuthentication
  let entry := Compromise.Event.Authentication participant
  step with ⟨ fun _ => entry ⟩ by
    simp[SubTraceInvariant.invariant, ErasableProofEntry.erase]
    trivial
  unfold participantAuthenticationCompromised participantAuthenticationCompromisedAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind








@[grind]
def publishCompromisedMessages.loopInv
  [ExecTraceTypes] [ProofTraceTypes]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  (comp_handle: Nat)
  (numbers: List Nat)
  : numbers.Cursor × PUnit → ProofTrace → Prop
:=
  fun (_, elements) tr =>
      True
      -- participantConfidentialityCompromisedAt tr.erase participant comp_handle

theorem publishCompromisedMessages.loopInv_le
  [ExecTraceTypes] [ProofTraceTypes]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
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
  grind [participantConfidentialityCompromisedAt_le, publishCompromisedMessages.loopInv]

grind_pattern [grind_later] publishCompromisedMessages.loopInv_le => tr1 ≤ tr2, publishCompromisedMessages.loopInv handle numbers x tr1


omit [BytesFunctor] in
theorem entry_at_implies_erase_entry_at_generic
  (ExecT : Type)
  [ExecTraceTypes] [ExecTraceTypes.Has ExecT] [ProofTraceTypes]
  [inst : ErasableProofEntry ExecT ExecT]
  [ExecEntryAssociatedWithProofEntry ExecT ExecT]
  [ProofTraceTypes.Has ExecT]
  (h : inst = ErasableProofEntry.default ExecT)
  (tr : ProofTrace) (x:Nat) (entry: ExecT)
  (h_at?_x : tr.at? x = some entry)
  : tr.erase.at? x = some entry
  := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists]
    grind[ErasableProofEntry.erase]

@[grind .]
theorem entry_at_implies_erase_entry_at
  [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT] [ProofTraceTypes] [ProofTraceTypes.Has ExecEntryT]
  (tr : ProofTrace) (x:Nat) (entry: ExecEntryT) (h_at?_x : tr.at? x = some entry) : tr.erase.at? x = some entry
  := by
    apply entry_at_implies_erase_entry_at_generic (ExecT:=ExecEntryT) (inst:=ErasableProofEntry.default ExecEntryT) (by grind)
    grind

omit [BytesFunctor] in
@[grind .]
theorem Compromise.entry_at_implies_erase_entry_at
  [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT] [ProofTraceTypes] [ProofTraceTypes.Has ExecEntryT]
  (tr : ProofTrace) (x:Nat) (entry: ExecEntryT) (h_at?_x : tr.at? x = some entry) : tr.erase.at? x = some entry
  := by
    apply entry_at_implies_erase_entry_at_generic (ExecT:=ExecEntryT) (inst:=ErasableProofEntry.default ExecEntryT) (by grind)
    grind

@[grind .]
theorem erase_entry_at_implies_entry_at
  [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT] [ProofTraceTypes]
  [ProofTraceTypes.Has ExecEntryT]
  (tr : ProofTrace) (x:Nat) (entry: ExecEntryT)
  (h_at?_x : tr.erase.at? x = some entry)
  : tr.at? x = some entry := by
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase] at h_at?_x
    simp[Trace.at?_eq_some]
    grind


@[instance]
public
theorem tryPublishMessage_ParticipantCompromised.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Network.ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Network.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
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
      step by
        simp[Bytes.Publishable]
        simp[SubTraceInvariant.invariant] at proof_entry_inv
        have : msg_proof_entry.payload = entry.payload := by
          rw[entry_eq_proof_entry]
          simp[ErasableProofEntry.erase]
          done

        constructor
        . grind
        . obtain pub | ⟨ knowable, inv ⟩  := proof_entry_inv
          . grind
          . have : (ConfidentialCommunicationLabel msg_handle).isCorrupt tr.erase := by
              simp[ConfidentialCommunicationLabel]
              refine ⟨msg_proof_entry, ?_⟩
              constructor
              . grind
              . left
                have : msg_proof_entry.receiver = entry.receiver := by
                  rw[entry_eq_proof_entry]
                  simp[ErasableProofEntry.erase]
                  done
                grind
            grind[Bytes.KnowableBy, Label.canFlow]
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
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Network.ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Network.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  (participant : Participant) (msg_handle: Nat)
  : HoareTriple
    (tryPublishMessage_SingleMessageCompromised participant msg_handle)
    (fun tr => singleMessageConfidentialityCompromised tr.erase msg_handle)
    (fun _i _tr => True)
:= by
  unfold tryPublishMessage_SingleMessageCompromised

  -- getEntry comp_handle
  step

  split
  . split
    . rename_i entry getEntry_post h
      simp at getEntry_post
      obtain ⟨msg_proof_entry, entry_eq_proof_entry, proof_entry_inv, proof_entry_at⟩ := getEntry_post
      step by
        simp[Bytes.Publishable]
        simp[SubTraceInvariant.invariant] at proof_entry_inv
        have : msg_proof_entry.payload = entry.payload := by
          rw[entry_eq_proof_entry]
          simp[ErasableProofEntry.erase]
          done

        constructor
        . grind
        . obtain pub | ⟨ knowable, inv ⟩  := proof_entry_inv
          . grind
          . have : (ConfidentialCommunicationLabel msg_handle).isCorrupt tr.erase := by
              simp[ConfidentialCommunicationLabel]
              refine ⟨msg_proof_entry, ?_⟩
              constructor
              . grind
              . right
                have : msg_proof_entry.receiver = entry.receiver := by
                  rw[entry_eq_proof_entry]
                  simp[ErasableProofEntry.erase]
                  done
                grind
            grind[Bytes.KnowableBy, Label.canFlow]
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
theorem tryPublishCompromisedMessage.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Network.ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Network.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  (comp_handle msg_handle: Nat)
  : HoareTriple
    (tryPublishCompromisedMessage comp_handle msg_handle)
    (fun tr => True)-- ∃ handle, participantConfidentialityCompromisedAt tr.erase participant handle)
    (fun i tr =>
      -- participant still compromised
      True
    )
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
        simp [ErasableProofEntry.erase] at entry_eq
        grind
      grind

    -- getEntry?
    step by
      grind[participantConfidentialityCompromised, Compromise.Event.participant]

    trivial

  . -- Event.MessageConfidentiality
    split
    . rename_i comp_entry participant comp_message_handle getEntry_post handles_eq
      have : singleMessageConfidentialityCompromisedAt tr.erase comp_message_handle comp_handle := by
        dsimp only[getEntryExtended.post] at *
        obtain ⟨comp_proof_entry, entry_eq, _⟩ := getEntry_post
        have : comp_proof_entry = Compromise.Event.MessageConfidentiality participant comp_message_handle := by
          simp [ErasableProofEntry.erase] at entry_eq
          grind
        simp[singleMessageConfidentialityCompromisedAt]
        sorry

      step by
        grind[singleMessageConfidentialityCompromised]

      trivial
    . step
      trivial
  done



@[instance]
public
theorem publishCompromisedMessages.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [ProofTraceTypes.Has Network.ExecEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Network.ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  (comp_handle: Nat)
  : HoareTriple
    (publishCompromisedMessages comp_handle)
    (fun tr => ∃ participant, participantConfidentialityCompromisedAt tr.erase participant comp_handle)
    (fun _i _tr => True)
:= by
  unfold publishCompromisedMessages

  step with ⟨({
    inv  := loopInv comp_handle (0...comp_handle).toList, step := ?_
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
    cases x --<;>
    . simp[loopInv]
      done
    . simp[loopInv]
      done
    done
  done



@[instance]
theorem compromiseParticipantConfidentiality.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [ProofTraceTypes.Has Network.ExecEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Network.ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  (participant: Participant)
  : HoareTriple (compromiseParticipantConfidentiality participant)
    (fun _ => True)
    (fun _ tr => participantConfidentialityCompromised tr.erase participant )
:= by
  unfold compromiseParticipantConfidentiality

  -- appendEntry
  let entry := Compromise.Event.Confidentiality participant
  step with ⟨ fun _ => entry ⟩ by
    simp[SubTraceInvariant.invariant, ErasableProofEntry.erase]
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
  have h_erase_at?_x : tr.erase.at? r = some (Compromise.Event.Confidentiality participant) := by
    simp[Trace.at?_eq_some] at h_at?_r
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind

  grind


@[instance]
public
theorem sendAuthenticatedConfidentialAttacker.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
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
  let entry : ExecEntryT := ({sender, receiver, payload:=msg}:ExecEntryT)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ErasableProofEntry.erase, SubTraceInvariant.invariant]
    grind
  unfold authenticatedConfidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind


public
theorem sendAuthenticatedConfidential.pre_le
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  (tr1 tr2 : ProofTrace)
  (sender receiver: Participant)
  (msg: Bytes)
  :
    tr1 ≤ tr2
    → (msg.Invariant tr1
        -- has to be ensured by higher layer, mainly concerning message label
        ∧ (msg.label tr1).canFlow (ConfidentialCommunicationLabel tr1.length) tr1.erase
        ∧ CommunicationInvariants.authenticatedConfidential tr1 sender receiver msg)
    → (msg.Invariant tr2
        -- has to be ensured by higher layer, mainly concerning message label
        ∧ (msg.label tr2).canFlow (ConfidentialCommunicationLabel tr2.length) tr2.erase
        ∧ CommunicationInvariants.authenticatedConfidential tr2 sender receiver msg)
  := by
    intro le pre
    refine ⟨ ?_, ?_, ?_ ⟩
    . grind
    . sorry
    . grind[CommunicationInvariants.authenticatedConfidential_later]

grind_pattern [grind_later] sendAuthenticatedConfidential.pre_le =>
tr1 ≤ tr2, msg.Invariant tr1, (msg.label tr1).canFlow (ConfidentialCommunicationLabel tr1.length) tr1.erase, CommunicationInvariants.authenticatedConfidential tr1 sender receiver msg


@[instance]
public
theorem sendAuthenticatedConfidential.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendAuthenticatedConfidential sender receiver msg)
    (fun tr => msg.Invariant tr
      -- has to be ensured by higher layer, mainly concerning message label
      ∧ (msg.label tr).canFlow (ConfidentialCommunicationLabel tr.length) tr.erase
      ∧ CommunicationInvariants.authenticatedConfidential tr sender receiver msg)
    (fun i tr => authenticatedConfidentialMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedConfidential
  dsimp only
  -- appendEntry
  let entry : ExecEntryT := ({sender, receiver, payload:=msg}:ExecEntryT)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ErasableProofEntry.erase, SubTraceInvariant.invariant]
    grind
  unfold authenticatedConfidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind

public
def receiveAuthenticatedConfidential.post
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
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
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]

public
theorem receiveAuthenticatedConfidential.post_le
  (sender receiver : Participant) (handle: Nat) (msg : Bytes) (tr1 tr2 : ProofTrace) :
  tr1 ≤ tr2 →
  receiveAuthenticatedConfidential.post sender receiver handle msg tr1 →
  receiveAuthenticatedConfidential.post sender receiver handle msg tr2
:= by
  simp[receiveAuthenticatedConfidential.post]
  intro le first
  grind[grind_later]

grind_pattern[grind_later] receiveAuthenticatedConfidential.post_le =>
tr1 ≤ tr2, receiveAuthenticatedConfidential.post sender receiver handle msg tr1

variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]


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
    simp[Trace.at?_eq_some, ErasableProofEntry.erase] at h_entry
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  clear h_entry
  -- guard
  step
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : SubTraceInvariant.invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    rewrite[←TraceInvariant.Has.inv_commutes (ProofEntryT := ProofEntryT)]
    rewrite[TraceInvariant.Has.inv_commutes]
    grind[Trace.at?_eq_some, Trace.invariant_at, TraceInvariant.Has.inv_commutes]
  simp[SubTraceInvariant.invariant] at entry_inv
  have : x = proof_entry.payload := by grind
  have : x.Invariant tr := by grind
  refine ⟨by grind, ?_,?_⟩
  . grind[CommunicationInvariants.authenticatedConfidential_later]
  . intro h_nauth_comp
    subst x
    simp[authenticatedConfidentialMessageSentAt]
    grind[ExecEntryT]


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
    simp[Trace.at?_eq_some, ErasableProofEntry.erase] at h_entry
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  clear h_entry
  -- guard
  step
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : SubTraceInvariant.invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    rewrite[←TraceInvariant.Has.inv_commutes (ProofEntryT := ProofEntryT)]
    rewrite[TraceInvariant.Has.inv_commutes]
    grind[Trace.at?_eq_some, Trace.invariant_at, TraceInvariant.Has.inv_commutes]
  simp[SubTraceInvariant.invariant] at entry_inv
  have : x = proof_entry.payload := by grind
  have : x.Invariant tr := by grind
  refine ⟨by grind, ?_,?_⟩
  . grind[CommunicationInvariants.authenticatedConfidential_later]
  . intro h_nauth_comp
    subst x
    simp[authenticatedConfidentialMessageSentAt]
    grind[ExecEntryT]


end Proof


section Reachability


@[expose]
public section

variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]


def sendAuthenticatedConfidentialAttacker.reachability: ReachabilityConfig where
  Input := Participant × Participant × Bytes × Nat
  -- knowledge of message and compromisation of sender
  PreCond input tr := input.snd.snd.fst.AttackerKnows tr
  step input := ⟨ _, sendAuthenticatedConfidentialAttacker input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd ⟩

def receiveAuthenticatedConfidentialAttacker.reachability: ReachabilityConfig where
  Input := Participant × Participant × Nat × Nat
  -- compromisation of receiver
  PreCond _ _ := True -- participantConfidentialityCompromised tr input.snd.fst
  step input := ⟨ _, receiveAuthenticatedConfidentialAttacker input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd ⟩

def compromiseParticipantAuthentication.reachability: ReachabilityConfig := .make compromiseParticipantAuthentication
def compromiseParticipantConfidentiality.reachability: ReachabilityConfig := .make compromiseParticipantConfidentiality

end


section

variable
  [ExecTraceTypes]
  [ExecTraceTypes.Has Compromise.ExecEntryT]

omit [BytesFunctor]

-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipantAuthentication
public
theorem compromiseParticipantAuthentication.preservesReachability
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has reachability config]
  (participant : Participant)
  : (compromiseParticipantAuthentication participant).PreservesReachability config (fun _x => True) (fun i tr => participantAuthenticationCompromisedAt tr participant i) := by
  -- don't want a generic preservesReachability for appendEntry as it would require having appendEntry.reachability in
  -- in the global transition system. Instead, do the proof manually.
  intro tr h_reach h_pre
  dsimp only[participantAuthenticationCompromisedAt]
  constructor
  . have := Traceful.PreservesReachability_base compromiseParticipantAuthentication.reachability config participant tr h_reach (by trivial)
    exact this.1
  . simp only [compromiseParticipantAuthentication, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append]

-- could also prove postcondition if necessary
public
theorem compromiseParticipantConfidentiality.preservesReachability
  [BytesFunctor]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has reachability config]
  (participant : Participant)
  : (compromiseParticipantConfidentiality participant).PreservesReachability config
    (fun _x => True)
    (fun _i _tr => True) -- participantConfidentialityCompromisedAt tr participant i)
  := by
    intro tr h_reach h_pre
    -- dsimp only[participantConfidentialityCompromisedAt]
    constructor
    . have := Traceful.PreservesReachability_base compromiseParticipantConfidentiality.reachability config participant tr h_reach (by trivial)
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
      -- simp[Trace.append, Trace.at?, Trace.at, Trace.length, TraceEntryHas.inj_proj_eq]
      -- grind

public
theorem sendAuthenticatedConfidentialAttacker.preservesReachability
  [BytesFunctor]
  [ExecTraceTypes.Has ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  [BaseAttackerKnowledge.Has baseAttackerKnowledge]
  -- [BaseAttackerKnowledge.Has Compromise.baseAttackerKnowledge]
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has reachability config]
  (sender receiver : Participant) (bytes : Bytes) (comp_handle: Nat)
  : (sendAuthenticatedConfidentialAttacker sender receiver bytes comp_handle).PreservesReachability config
    (fun tr => bytes.AttackerKnows tr)
    (fun i tr => authenticatedConfidentialMessageSentAt tr sender receiver bytes i) := by
  intro tr h_reach h_pre

  constructor
  . have := Traceful.PreservesReachability_base sendAuthenticatedConfidentialAttacker.reachability config (sender, receiver, bytes, comp_handle) tr h_reach (by grind[sendAuthenticatedConfidentialAttacker.reachability])
    exact this.1
  . simp only [sendAuthenticatedConfidentialAttacker, authenticatedConfidentialMessageSentAt, appendEntry, Traceful.run_bind, Traceful.run_mk]
    grind[Trace.at?_append]

public
theorem receiveAuthenticatedConfidentialAttacker.preservesReachability
  [BytesFunctor]
  [ExecTraceTypes.Has ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  (config : ReachabilityConfig)
  (sender receiver : Participant) (handle comp_handle: Nat)
  : (receiveAuthenticatedConfidentialAttacker sender receiver handle comp_handle).PreservesReachability config
    (fun _tr => True) -- participantConfidentialityCompromisedAt tr receiver comp_handle ∧ comp_handle.succ < tr.length)
    (fun _bytes _tr => True) -- bytes.AttackerKnows tr
  := by
    dsimp only [receiveAuthenticatedConfidentialAttacker, Traceful.PreservesReachability]
    intro tr h_reach h_pre

    apply Traceful.PreservesReachabilityFrom_bind
    . apply getEntryExtended.preservesReachability
    . assumption
    . trivial
    intro entry tr h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom_bind
    . apply guard_preservesReachability
    . assumption
    . grind
    intro _ tr h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom_bind
    . apply getEntryExtended.preservesReachability
    . assumption
    . trivial
    intro entry tr h_post h_reach h_le

    have sent_at : authenticatedConfidentialMessageSentAt tr entry.sender entry.receiver entry.payload handle := by
      simp[authenticatedConfidentialMessageSentAt]
      grind[ExecEntryT]

    apply Traceful.PreservesReachabilityFrom_bind
    . apply guard_preservesReachability
    . assumption
    . grind
    intro _ tr h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom_bind
    . apply guard_preservesReachability
    . assumption
    . grind
    intro _ tr h_post h_reach h_le

    -- have : participantConfidentialityCompromisedAt tr receiver comp_handle := by
    --   grind[participantConfidentialityCompromisedAt_le]
    -- have : authenticatedConfidentialMessageSentAt tr sender receiver entry.payload handle := by
    --   grind[authenticatedConfidentialMessageSentAt_le]
    -- have sent : authenticatedConfidentialMessageSent tr sender receiver entry.payload := by
    --   grind

    apply Traceful.PreservesReachabilityFrom_pure
    . assumption
    . trivial -- -- entry.payload.AttackerKnows tr, should follow from above
      -- apply authenticatedConfidentialMessageSent_participantCompromised_implies_attackerKnows
      -- . refine ⟨comp_handle, ?_⟩
      --   constructor
      --   . assumption
      --   . constructor
      --     . grind
      --     . grind
      -- . exact sent
    done


variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [ProofTraceTypes.Has Network.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]

-- analogous to LongTermKeys
@[expose]
public
def reachability.internal (i:Fin 4) : ReachabilityConfig := match i with
  | 0 => compromiseParticipantAuthentication.reachability
  | 1 => compromiseParticipantConfidentiality.reachability
  | 2 => receiveAuthenticatedConfidentialAttacker.reachability
  | 3 => sendAuthenticatedConfidentialAttacker.reachability


@[expose]
public
def reachability : ReachabilityConfig :=
  .combine reachability.internal


-- required in order to use the individual configs directly
public instance: ReachabilityConfig.HasStep compromiseParticipantAuthentication.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 0) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep compromiseParticipantConfidentiality.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 1) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep receiveAuthenticatedConfidentialAttacker.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 2) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep sendAuthenticatedConfidentialAttacker.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 3) (.combine (reachability.internal))


variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has Network.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [ProofTraceTypes.Has Network.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Network.ProofEntryT]
  [BaseAttackerKnowledge]
  [BaseAttackerKnowledgeTheorem]
  [AttackerKnowledgeTheorem]

public instance: ReachableImpliesInvariant compromiseParticipantAuthentication.reachability where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipantAuthentication.proof participant).pf
    unfold hoareTriple at *
    unfold compromiseParticipantAuthentication.reachability
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: ReachableImpliesInvariant compromiseParticipantConfidentiality.reachability where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipantConfidentiality.proof participant).pf
    unfold hoareTriple at *
    unfold compromiseParticipantConfidentiality.reachability
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: ReachableImpliesInvariant receiveAuthenticatedConfidentialAttacker.reachability where
  pf input := by
    have ⟨ sender, receiver, handle, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (receiveAuthenticatedConfidentialAttacker.proof sender receiver handle comp_handle).pf
    unfold hoareTriple at *
    unfold receiveAuthenticatedConfidentialAttacker.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind

public instance: ReachableImpliesInvariant sendAuthenticatedConfidentialAttacker.reachability where
  pf input := by
    have ⟨ sender, receiver, payload, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (sendAuthenticatedConfidentialAttacker.proof sender receiver payload comp_handle).pf
    unfold hoareTriple at *
    unfold sendAuthenticatedConfidentialAttacker.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    intro tr attknows inv
    grind[Bytes.AttackerKnows_implies_Publishable]

public instance: ∀ i, ReachableImpliesInvariant (reachability.internal i)
  | 0 => inferInstanceAs <| ReachableImpliesInvariant compromiseParticipantAuthentication.reachability
  | 1 => inferInstanceAs <| ReachableImpliesInvariant compromiseParticipantConfidentiality.reachability
  | 2 => inferInstanceAs <| ReachableImpliesInvariant receiveAuthenticatedConfidentialAttacker.reachability
  | 3 => inferInstanceAs <| ReachableImpliesInvariant sendAuthenticatedConfidentialAttacker.reachability

public instance: ReachableImpliesInvariant (reachability) := inferInstanceAs (ReachableImpliesInvariant (.combine reachability.internal))

end


end Reachability

end DY.Communication.AuthenticatedConfidential
