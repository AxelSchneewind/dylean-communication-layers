module

public import DY.Trace
public import DY.Bytes
public import DY.Actions.PersistentLocalState
import DY.Meta.Step

import all DY.Trace.Manipulation

public import DyleanExtensions.Trace.Basic
public import DyleanExtensions.Trace.Reachability
public import DyleanExtensions.Manipulation
public import DyleanExtensions.Actions.ProtocolEvent

namespace DY.Communication.Authenticated

variable [BytesFunctor]

section Execution

section compromise

namespace Compromise

public
structure CommunicationCompromiseEvent where
  participant: Participant
  deriving DecidableEq

public
instance : Repr CommunicationCompromiseEvent where
  reprPrec e _ := "compromised: " ++ e.participant

public
abbrev ExecEntryT := CommunicationCompromiseEvent

end Compromise

variable [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]

public
def compromiseParticipant (participant : Participant): Traceful Nat := do
  appendEntry (Compromise.CommunicationCompromiseEvent.mk participant)

@[expose]
public
def participantCompromisedAt (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
  := tr.at? i = some (Compromise.CommunicationCompromiseEvent.mk participant)

public
def participantCompromised (tr : ExecTrace) (participant : Participant) : Prop
  := ∃ i, participantCompromisedAt tr participant i

omit [BytesFunctor]
@[grind .]
public
theorem participantCompromisedAt_implies_participantCompromised
  (tr : ExecTrace) (participant : Participant) (i : Nat) :
    participantCompromisedAt tr participant i → participantCompromised tr participant
  := by
    grind[participantCompromised]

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

variable [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT]

public
def sendAuthenticatedAttacker [ExecTraceTypes.Has Compromise.ExecEntryT] (sender receiver : Participant) (msg: Bytes) (comp_handle: Nat): Traceful Nat := do
  let comp_entry: Compromise.ExecEntryT ← getEntryExtended comp_handle
  guard (comp_entry.participant = sender)
  let entry: ExecEntryT := {sender, receiver, payload:=msg}
  appendEntry entry

public
def sendAuthenticated (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry: ExecEntryT := {sender, receiver, payload:=msg}
  appendEntry entry

public
def receiveAuthenticated (sender : Participant) (handle: Nat): Traceful Bytes := do
  let entry: ExecEntryT ← getEntryExtended handle
  guard (entry.sender = sender)
  return entry.payload



-- definitions like MessageSentAt from Network.lean
@[expose, grind]
public
def authenticatedMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat) :=
  tr.at? i = some ({payload:=bytes, sender, receiver} : ExecEntryT)

@[expose, simp, grind]
public
def authenticatedMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  exists i, authenticatedMessageSentAt tr sender receiver bytes i

public
theorem authenticatedMessageSentAt_le (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → authenticatedMessageSentAt tr1 sender receiver bytes i
    → authenticatedMessageSentAt tr2 sender receiver bytes i
  := by unfold authenticatedMessageSentAt; grind[Trace.at?_le]

grind_pattern [grind_later] authenticatedMessageSentAt_le =>
tr1 ≤ tr2, authenticatedMessageSentAt tr1 sender receiver bytes i

public
theorem authenticatedMessageSentAt_le' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → authenticatedMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length
    → authenticatedMessageSentAt tr1 sender receiver bytes i
  := by unfold authenticatedMessageSentAt; grind[Trace.at?_eq_some]

grind_pattern [grind_later] authenticatedMessageSentAt_le' =>
tr1 ≤ tr2, i < tr1.length, authenticatedMessageSentAt tr1 sender receiver bytes i

public
theorem authenticatedMessageSent_le (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2
    → authenticatedMessageSent tr1 sender receiver bytes
    → authenticatedMessageSent tr2 sender receiver bytes
  := by
    unfold authenticatedMessageSent
    have := authenticatedMessageSentAt_le tr1 tr2 sender receiver bytes
    grind[authenticatedMessageSentAt_le]

grind_pattern [grind_later] authenticatedMessageSent_le =>
tr1 ≤ tr2, authenticatedMessageSent tr1 sender receiver bytes


section AttackerKnows

public
def baseAttackerKnowledge [ExecTraceTypes] : SubBaseAttackerKnowledge ExecEntryT where
  attackerKnows _tr entry msg := entry.payload = msg

public
def Compromise.baseAttackerKnowledge [ExecTraceTypes] : SubBaseAttackerKnowledge Compromise.ExecEntryT where
  attackerKnows _tr _entry _msg := False

variable
    [BaseAttackerKnowledge] [AttackerKnowledge]
    [BaseAttackerKnowledge.Has baseAttackerKnowledge]

@[grind .]
public
theorem authenticatedMessageSentAt_implies_attackerKnows
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : authenticatedMessageSentAt tr sender receiver bytes i
    → bytes.AttackerKnows tr
  := by
    intro h
    simp[authenticatedMessageSentAt] at h
    apply Bytes.AttackerKnows.prove_from_base
    apply Trace.prove_BaseAttackerKnows baseAttackerKnowledge
    . exact h
    . grind[baseAttackerKnowledge]

@[grind .]
public
theorem authenticatedMessageSent_implies_attackerKnows
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : authenticatedMessageSent tr sender receiver bytes
    → bytes.AttackerKnows tr
  := by
    intro h
    simp[authenticatedMessageSent, authenticatedMessageSentAt] at h
    obtain ⟨ i, h ⟩ := h
    apply Bytes.AttackerKnows.prove_from_base
    apply Trace.prove_BaseAttackerKnows baseAttackerKnowledge
    . exact h
    . grind[baseAttackerKnowledge]

end AttackerKnows


variable [ExecTraceTypes.Has Compromise.ExecEntryT]
omit [BytesFunctor]

public
theorem participantCompromisedAt_le
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantCompromisedAt tr1 participant i → participantCompromisedAt tr2 participant i
  := by unfold participantCompromisedAt; grind

grind_pattern [grind_later] participantCompromisedAt_le =>
tr1 ≤ tr2, participantCompromisedAt tr1 participant i


public
theorem participantCompromised_le
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantCompromised tr1 participant → participantCompromised tr2 participant
    := by unfold participantCompromised participantCompromisedAt; grind

grind_pattern [grind_later] participantCompromised_le =>
tr1 ≤ tr2, participantCompromised tr1 participant




end Execution

section Proof

namespace Compromise

public
abbrev ProofEntryT := ExecEntryT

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
  invariant _ _ := True

end Compromise

public
abbrev ProofEntryT := ExecEntryT

public
instance: ErasableProofEntry ExecEntryT ProofEntryT := ErasableProofEntry.default ExecEntryT

public
instance: ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT where


public
class CommunicationInvariants [BytesFunctor] [ExecTraceTypes] [ProofTraceTypes] where
  authenticated : ProofTrace → Participant → Participant → Bytes → Prop

  authenticated_later : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → authenticated tr1 sender receiver payload →
    authenticated tr2 sender receiver payload

grind_pattern [grind_later] CommunicationInvariants.authenticated_later =>
tr1 ≤ tr2, CommunicationInvariants.authenticated tr1 sender receiver payload


-- entry invariant
public
instance
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes] [BytesInvariants]
  [CommunicationInvariants]
  : SubTraceInvariant ProofEntryT
where
  invariant tr entry :=
    -- TODO: use IsWellFormed Bytes.Publishable entry instead?
    Bytes.Publishable entry.payload tr ∧
    (CommunicationInvariants.authenticated tr entry.sender entry.receiver entry.payload ∨ participantCompromised tr.erase entry.sender)

public
theorem authenticatedMessageSentAt_imp_CommunicationInvariants
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [CommunicationInvariants]
  [SubTraceInvariant Compromise.ProofEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT] [ProofTraceTypes.Has Compromise.ProofEntryT] [TraceInvariant.Has Compromise.ProofEntryT]
  [ExecTraceTypes.Has ExecEntryT] [ProofTraceTypes.Has ProofEntryT] [TraceInvariant.Has ProofEntryT]
  (sender receiver: Participant) (bytes: Bytes)
  (i: Nat)
  (tr: ProofTrace)
  : tr.Invariant →
    authenticatedMessageSentAt tr.erase sender receiver bytes i →
    (CommunicationInvariants.authenticated (tr.prefix i) sender receiver bytes ∨ participantCompromised (tr.erase.prefix i) sender)
:= by
  intro h_inv h_ev
  have := Trace.invariant_at tr i (by grind [authenticatedMessageSentAt]) h_inv
  suffices SubTraceInvariant.invariant (tr.prefix i) ({sender, receiver, payload:=bytes}:ExecEntryT) by
    simp_all [SubTraceInvariant.invariant]
  rewrite [← TraceInvariant.Has.inv_commutes]
  simp [authenticatedMessageSentAt, Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase] at h_ev
  grind

public
instance baseAttackerKnowledgeTheorem
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [CommunicationInvariants]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [SubTraceInvariant Compromise.ProofEntryT]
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
    rw [←attackerKnows]
    grind

public
instance Compromise.baseAttackerKnowledgeTheorem
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [SubTraceInvariant Compromise.ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  : SubBaseAttackerKnowledgeTheorem Compromise.ProofEntryT Compromise.baseAttackerKnowledge
where
  pf trBefore entry b := by
    intro invBefore attackerKnows
    simp [baseAttackerKnowledge, ErasableProofEntry.erase] at attackerKnows

@[instance]
theorem compromiseParticipant.proof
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
  : HoareTriple (compromiseParticipant participant) (fun _ => True) (fun _ tr => participantCompromised tr.erase participant )
:= by
  unfold compromiseParticipant
  let entry : Compromise.CommunicationCompromiseEvent := {participant}
  step with ⟨ fun _ => entry⟩ by
    simp[SubTraceInvariant.invariant, ErasableProofEntry.erase]
    grind
  simp[participantCompromised, participantCompromisedAt]
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem?
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind


variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [TraceInvariant.Has ProofEntryT]


variable
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT] in

@[instance]
public
theorem sendAuthenticatedAttacker.proof
  [BytesInvariantsProofs]
  (sender receiver: Participant)
  (msg: Bytes) (comp_handle: Nat)
  : HoareTriple
    (sendAuthenticatedAttacker sender receiver msg comp_handle)
    (fun tr => msg.Publishable tr ∧ participantCompromised tr.erase sender)
    -- could probably drop the postcondition
    (fun i tr => authenticatedMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedAttacker
  dsimp only
  -- getEntry
  step
  rename_i p; clear p
  -- guard
  step
  -- appendEntry
  let entry := ({sender, receiver, payload:=msg} : ExecEntryT)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ErasableProofEntry.erase, SubTraceInvariant.invariant]
    grind
  unfold authenticatedMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticated)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind

public
abbrev sendAuthenticated.pre (sender receiver : Participant) (msg: Bytes) (tr : ProofTrace) [BytesInvariantsProofs] : Prop :=
  msg.Publishable tr ∧ CommunicationInvariants.authenticated tr sender receiver msg


@[instance]
public
theorem sendAuthenticated.proof
  [BytesInvariantsProofs]
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendAuthenticated sender receiver msg)
    (fun tr => sendAuthenticated.pre sender receiver msg tr)
    (fun i tr => authenticatedMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticated
  dsimp only
  -- appendEntry
  let entry := ({sender, receiver, payload:=msg} : ExecEntryT)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ErasableProofEntry.erase, SubTraceInvariant.invariant]
    grind
  unfold authenticatedMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticated)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind

public
abbrev receiveAuthenticated.post (sender : Participant) (handle: Nat) (msg: Bytes) (tr : ProofTrace) : Prop :=
    msg.Publishable tr ∧ ((∃ receiver', authenticatedMessageSentAt tr.erase sender receiver' msg handle) ∨ participantCompromised tr.erase sender)



@[instance]
public
theorem receiveAuthenticated.proof
  [BytesInvariantsProofs]
  (sender : Participant)
  (handle: Nat)
  : HoareTriple
    (receiveAuthenticated sender handle)
    (fun _ => True)
    (fun msg tr => receiveAuthenticated.post sender handle msg tr)
:= by
  apply HoareTriple.mk
  unfold receiveAuthenticated
  -- getEntry
  step
  -- get postcondition of getEntry
  have h_entry : ∃ proofEntry:ProofEntryT,
      entry = ErasableProofEntry.erase proofEntry ∧
      SubTraceInvariant.invariant (tr.prefix handle) proofEntry ∧
      tr.at? handle = some proofEntry := by grind
  have: entry.payload.Publishable tr := by
    simp [ErasableProofEntry.erase, SubTraceInvariant.invariant] at h_entry
    grind
  have entry_at_handle : tr.erase.at? handle = some entry := by
    simp[Trace.at?_eq_some, ErasableProofEntry.erase] at h_entry
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  clear h_entry
  -- clear postcondition
  rename_i p; clear p
  -- guard
  step
  -- pure
  step
  constructor
  . grind
  . left
    refine ⟨ entry.receiver, ?_ ⟩
    grind[ExecEntryT]

end Proof


section Reachability

section

omit [BytesFunctor]

@[expose]
public section

variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT] [ ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT] [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]


def sendAuthenticatedAttacker.reachability: ReachabilityConfig where
  Input := Participant × Participant × Bytes × Nat
  -- without participantCompromisedAt, cannot show ReachableImpliesInvariant as easily
  PreCond input tr := input.snd.snd.fst.AttackerKnows tr ∧ participantCompromisedAt tr input.fst input.snd.snd.snd
  step input := ⟨ _, sendAuthenticatedAttacker input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd ⟩

def receiveAuthenticated.reachability: ReachabilityConfig where
  Input := Participant × Nat
  PreCond _input _tr := True
  step input := ⟨ _, receiveAuthenticated input.fst input.snd ⟩

def compromiseParticipant.reachability: ReachabilityConfig := .make (fun (participant) => compromiseParticipant participant)

-- analogous to LongTermKeys
def reachability.internal (i:Fin 3) : ReachabilityConfig := match i with
      | 0 => compromiseParticipant.reachability
      | 1 => receiveAuthenticated.reachability
      | 2 => sendAuthenticatedAttacker.reachability

def reachability : ReachabilityConfig :=
  .combine reachability.internal

-- required in order to use the individual configs directly
public instance: ReachabilityConfig.HasStep compromiseParticipant.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 0) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep receiveAuthenticated.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 1) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep sendAuthenticatedAttacker.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 2) (.combine (reachability.internal))

end



-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipant
public
theorem compromiseParticipant.preservesReachability
  [ExecTraceTypes]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has reachability config]
  (participant : Participant)
  : (compromiseParticipant participant).PreservesReachability config (fun _x => True) (fun i tr => participantCompromisedAt tr participant i) := by
  intro tr h_reach h_pre
  dsimp only[participantCompromisedAt]
  constructor
  . have := Traceful.PreservesReachability_base compromiseParticipant.reachability config participant tr h_reach (by trivial)
    exact this.1
  . simp only [compromiseParticipant, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append]

public
theorem sendAuthenticatedAttacker.preservesReachability
  [BytesFunctor]
  [ExecTraceTypes]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has reachability config]
  (sender receiver : Participant) (msg : Bytes) (comp_handle: Nat)
  : (sendAuthenticatedAttacker sender receiver msg comp_handle).PreservesReachability config (fun tr => msg.AttackerKnows tr ∧ participantCompromisedAt tr sender comp_handle) (fun i tr => authenticatedMessageSentAt tr sender receiver msg i) := by
  intro tr h_reach h_pre
  dsimp only[authenticatedMessageSentAt]
  constructor
  . have := Traceful.PreservesReachability_base sendAuthenticatedAttacker.reachability config (sender, receiver, msg, comp_handle) tr h_reach h_pre
    exact this.1
  . simp only [sendAuthenticatedAttacker, appendEntry, Traceful.run_bind, Traceful.run_mk]
    grind[Trace.at?_append]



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
  [BaseAttackerKnowledge] [AttackerKnowledge]
  [BaseAttackerKnowledgeTheorem] [AttackerKnowledgeTheorem]

public instance: ReachableImpliesInvariant compromiseParticipant.reachability where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipant.proof participant).pf
    unfold hoareTriple at *
    unfold compromiseParticipant.reachability
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: ReachableImpliesInvariant receiveAuthenticated.reachability where
  pf input := by
    have ⟨ sender, handle ⟩ := input
    apply HoareTriple.mk
    let pf := (receiveAuthenticated.proof sender handle).pf
    unfold hoareTriple at *
    unfold receiveAuthenticated.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.AttackerKnows_implies_Publishable]

public instance: ReachableImpliesInvariant sendAuthenticatedAttacker.reachability where
  pf input := by
    have ⟨ sender, receiver, payload, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (sendAuthenticatedAttacker.proof sender receiver payload comp_handle).pf
    unfold hoareTriple at *
    unfold sendAuthenticatedAttacker.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.AttackerKnows_implies_Publishable]

public instance: ∀ i, ReachableImpliesInvariant (reachability.internal i)
  | 0 => inferInstanceAs <| ReachableImpliesInvariant compromiseParticipant.reachability
  | 1 => inferInstanceAs <| ReachableImpliesInvariant receiveAuthenticated.reachability
  | 2 => inferInstanceAs <| ReachableImpliesInvariant sendAuthenticatedAttacker.reachability

public instance: ReachableImpliesInvariant (reachability) := inferInstanceAs (ReachableImpliesInvariant (.combine reachability.internal))

end


end Reachability

end DY.Communication.Authenticated
