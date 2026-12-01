module

public import DY.Trace
public import DY.Bytes
public import DY.Label.Basic
public import DY.Actions.PersistentLocalState
import DY.Meta.Step

import all DY.Trace.Invariant

public import DyleanExtensions

namespace DY.Communication.AuthenticatedConfidential

variable [BytesFunctor]

section Execution

namespace Compromise

public
structure CommunicationConfidentialityCompromiseEvent where
  participant: Participant
  deriving DecidableEq

public
structure CommunicationAuthenticationCompromiseEvent where
  participant: Participant
  deriving DecidableEq


public
instance : Repr CommunicationAuthenticationCompromiseEvent where
  reprPrec e _ := "compromised authentication: " ++ e.participant

public
instance : Repr CommunicationConfidentialityCompromiseEvent where
  reprPrec e _ := "compromised confidentiality: " ++ e.participant

#combine into ExecEntryT, baseAttackerKnowledge from
  ProtocolEvent CommunicationAuthenticationCompromiseEvent,
  ProtocolEvent CommunicationConfidentialityCompromiseEvent

end Compromise

section compromise

variable [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]

public
def compromiseParticipantAuthentication
  (participant : Participant): Traceful Unit := do
  ProtocolEvent.logEvent (Compromise.CommunicationConfidentialityCompromiseEvent.mk participant)

@[expose]
public
def participantAuthenticationCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.EventLoggedAt (Compromise.CommunicationConfidentialityCompromiseEvent.mk participant) i

public
def participantAuthenticationCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantAuthenticationCompromisedAt tr participant i

public
def compromiseParticipantConfidentiality
  (participant : Participant): Traceful Unit := do
  ProtocolEvent.logEvent (Compromise.CommunicationConfidentialityCompromiseEvent.mk participant)

@[expose]
public
def participantConfidentialityCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.EventLoggedAt (Compromise.CommunicationConfidentialityCompromiseEvent.mk participant) i

public
def participantConfidentialityCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantConfidentialityCompromisedAt tr participant i

end compromise


public
structure ExecEntryT where
  payload : Bytes
  sender : Participant
  receiver : Participant
  deriving DecidableEq

public
instance [Repr Bytes] : Repr ExecEntryT where
  reprPrec e _ := "communication: " ++ (repr e.payload) ++ " (" ++ e.sender ++ " → " ++ e.receiver ++ ")"

-- Differs from authenticated
public
def baseAttackerKnowledge [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]: SubBaseAttackerKnowledge ExecEntryT where
  attackerKnows tr entry msg := entry.payload = msg ∧ (participantAuthenticationCompromised tr entry.receiver)


variable [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT]

-- Still add attacker function here that does not require higher layer predicates
-- and requires message to be known?
-- How about receive? Attacker can learn from trace entry after compromising.
public
def sendAuthenticatedConfidentialAttacker (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: ExecEntryT)
  appendEntry entry

public
def sendAuthenticatedConfidential (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: ExecEntryT)
  appendEntry entry

public
def receiveAuthenticatedConfidential (sender receiver : Participant) (handle: Nat): Traceful Bytes :=
  do
  let entry: ExecEntryT ← getEntryExtended handle
  -- differs from authenticated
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
  exists i, authenticatedConfidentialMessageSentAt tr sender receiver bytes i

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


end Execution

section Proof

namespace Compromise

public instance
  [ExecTraceTypes] [ProofTraceTypes]
  : ProtocolEvent.EventInv CommunicationAuthenticationCompromiseEvent
  where
    invariant _ _ := True

public instance
  [ExecTraceTypes] [ProofTraceTypes]
  : ProtocolEvent.EventInv CommunicationConfidentialityCompromiseEvent
  where
    invariant _ _ := True

#combine into ProofEntryT, SubTraceInvariant, SubBaseAttackerKnowledgeTheorem from
  ProtocolEvent CommunicationAuthenticationCompromiseEvent,
  ProtocolEvent CommunicationConfidentialityCompromiseEvent

end Compromise

public
abbrev ProofEntryT := ExecEntryT

public
instance: ErasableProofEntry ExecEntryT ProofEntryT := ErasableProofEntry.default ExecEntryT

public
instance: ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT where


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
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  (participant : Participant) : Label := {
  isCorrupt tr := participantAuthenticationCompromised tr participant
  isCorruptLater tr1 tr2 := participantAuthenticationCompromised_le tr1 tr2 participant
}

-- entry invariant
public
instance
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes] [BytesInvariants]
  [CommunicationInvariants]
  : SubTraceInvariant ProofEntryT
where
  invariant tr entry :=
      entry.payload.Publishable tr
    ∨ (entry.payload.KnowableBy (ConfidentialCommunicationLabel entry.receiver) tr
    ∧ (CommunicationInvariants.authenticatedConfidential tr entry.sender entry.receiver entry.payload))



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
      have : (ConfidentialCommunicationLabel entry.receiver).isCorrupt tr := by
        simp[ConfidentialCommunicationLabel]
        grind[participantAuthenticationCompromised_le]
      obtain ⟨ pub, invBefore ⟩ := invBefore
      . grind
      . have : (entry.payload.label trBefore).canFlow (ConfidentialCommunicationLabel entry.receiver) tr := by grind
        grind[Label.canFlow]
      done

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
  step by simp[ProtocolEvent.EventInv.invariant]
  trivial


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
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendAuthenticatedConfidentialAttacker sender receiver msg)
    (fun tr => msg.Publishable tr ∧ participantAuthenticationCompromised tr.erase sender)
    (fun i tr => authenticatedConfidentialMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedConfidentialAttacker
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
      ∧ (msg.label tr).canFlow (ConfidentialCommunicationLabel receiver) tr.erase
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

@[instance]
public
theorem receiveAuthenticatedConfidential.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  (sender receiver : Participant)
  (handle: Nat)
  : HoareTriple
    (receiveAuthenticatedConfidential sender receiver handle)
    (fun _ => True)
    (fun msg tr =>
      (msg.Invariant tr ∧
      (¬ msg.Publishable tr
        → ¬ participantConfidentialityCompromised tr.erase receiver
        → ¬ participantAuthenticationCompromised tr.erase sender
        → CommunicationInvariants.authenticatedConfidential tr sender receiver msg
      ) ∧
      (¬ participantAuthenticationCompromised tr.erase sender
        → authenticatedConfidentialMessageSentAt tr.erase sender receiver msg handle
      ))
    )
:= by
  apply HoareTriple.mk
  unfold receiveAuthenticatedConfidential
  -- getEntry
  step
  -- postcondition of getEntry
  have h_entry : ∃ proofEntry:ProofEntryT,
      entry = ErasableProofEntry.erase proofEntry ∧
      SubTraceInvariant.invariant (tr.prefix handle) proofEntry ∧
      tr.at? handle = some proofEntry := by grind
  obtain ⟨ proof_entry, h_entry ⟩ := h_entry
  have : proof_entry = entry := by
    simp[ErasableProofEntry.erase] at h_entry
    grind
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


section

variable
  [ExecTraceTypes]
  [ExecTraceTypes.Has Compromise.ExecEntryT]

omit [BytesFunctor]

-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipantAuthentication
public
theorem compromiseParticipantAuthentication.preservesReachability
  (config : ReachabilityConfig)
  (participant : Participant)
  : (compromiseParticipantAuthentication participant).PreservesReachability config (fun _x => True) (fun _ tr => participantAuthenticationCompromised tr participant) := by
  dsimp only [compromiseParticipantAuthentication, Traceful.PreservesReachability]
  intro tr h_reach h_pre
  simp[participantAuthenticationCompromised, participantAuthenticationCompromisedAt]
  apply ProtocolEvent.logEvent.preservesReachability
  . assumption
  . trivial
section

end


variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT] [ ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT] [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]

@[expose]
public section
-- using abbrev instead of def allows these to be unfolded by simp

abbrev sendAuthenticatedConfidentialAttacker.reachability: ReachabilityConfig where
  Input := Participant × Participant × Bytes
  -- knowledge of message and compromisation of sender
  PreCond input tr := input.snd.snd.AttackerKnows tr ∧ participantAuthenticationCompromised tr input.fst
  step input := ⟨ _, sendAuthenticatedConfidentialAttacker input.fst input.snd.fst input.snd.snd ⟩

abbrev receiveAuthenticatedConfidential.reachability: ReachabilityConfig where
  Input := Participant × Participant × Nat
  -- compromisation of receiver
  PreCond input tr := participantConfidentialityCompromised tr input.snd.fst
  step input := ⟨ _, receiveAuthenticatedConfidential input.fst input.snd.fst input.snd.snd ⟩

abbrev compromiseParticipantAuthentication.reachability: ReachabilityConfig := .make compromiseParticipantAuthentication


-- analogous to LongTermKeys
def reachability.internal (i:Fin 3) : ReachabilityConfig := match i with
  | 0 => compromiseParticipantAuthentication.reachability
  | 1 => receiveAuthenticatedConfidential.reachability
  | 2 => sendAuthenticatedConfidentialAttacker.reachability


def reachability : ReachabilityConfig :=
  .combine reachability.internal

end

-- required in order to use the individual configs directly
public instance: ReachabilityConfig.HasStep compromiseParticipantAuthentication.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 0) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep receiveAuthenticatedConfidential.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 1) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep sendAuthenticatedConfidentialAttacker.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 2) (.combine (reachability.internal))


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

public instance: ReachableImpliesInvariant receiveAuthenticatedConfidential.reachability where
  pf input := by
    have ⟨ sender, receiver, handle ⟩ := input
    apply HoareTriple.mk
    let pf := (receiveAuthenticatedConfidential.proof sender receiver handle).pf
    unfold hoareTriple at *
    unfold receiveAuthenticatedConfidential.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.AttackerKnows_implies_Publishable]

public instance: ReachableImpliesInvariant sendAuthenticatedConfidentialAttacker.reachability where
  pf input := by
    have ⟨ sender, receiver, payload ⟩ := input
    apply HoareTriple.mk
    let pf := (sendAuthenticatedConfidentialAttacker.proof sender receiver payload).pf
    unfold hoareTriple at *
    unfold sendAuthenticatedConfidentialAttacker.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.AttackerKnows_implies_Publishable]

public instance: ∀ i, ReachableImpliesInvariant (reachability.internal i)
  | 0 => inferInstanceAs <| ReachableImpliesInvariant compromiseParticipantAuthentication.reachability
  | 1 => inferInstanceAs <| ReachableImpliesInvariant receiveAuthenticatedConfidential.reachability
  | 2 => inferInstanceAs <| ReachableImpliesInvariant sendAuthenticatedConfidentialAttacker.reachability

public instance: ReachableImpliesInvariant (reachability) := inferInstanceAs (ReachableImpliesInvariant (.combine reachability.internal))

end


end Reachability

end DY.Communication.AuthenticatedConfidential
