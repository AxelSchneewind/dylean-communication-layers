module

public import DY.Trace
public import DY.Bytes
public import DY.Bytes.AttackerKnowledge
public import DY.Actions.PersistentLocalState
import DY.Meta.Step

import all DY.Trace.Manipulation

public import DyleanExtensions.Trace.Basic
public import DyleanExtensions.Trace.Reachability
public import DyleanExtensions.Manipulation
public import DyleanExtensions.Actions.ProtocolEvent

namespace DY.Communication.Authenticated

variable [Bytes.Def]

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
abbrev TracePart.Exec := CommunicationCompromiseEvent

end Compromise

variable [ExecTrace.Def] [ExecTrace has% Compromise]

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

omit [Bytes.Def]
@[grind .]
public
theorem participantCompromisedAt_implies_participantCompromised
  (tr : ExecTrace) (participant : Participant) (i : Nat) :
    participantCompromisedAt tr participant i → participantCompromised tr participant
  := by
    grind[participantCompromised]

end compromise


public
structure TracePart.Exec where
  payload : Bytes
  sender : Participant
  receiver : Participant
  deriving DecidableEq

public
instance [Repr Bytes] : Repr TracePart.Exec where
  reprPrec e _ := "communication: " ++ (repr e.payload) ++ " (" ++ e.sender ++ " → " ++ e.receiver ++ ")"

variable [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]

public
def sendAuthenticatedAttacker [ExecTrace has% Compromise] (sender receiver : Participant) (msg: Bytes) (comp_handle: Nat): Traceful Nat := do
  let comp_entry: Compromise.TracePart.Exec ← getEntryExtended comp_handle
  guard (comp_entry.participant = sender)
  let entry: TracePart.Exec := {sender, receiver, payload:=msg}
  appendEntry entry

public
def sendAuthenticated (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry: TracePart.Exec := {sender, receiver, payload:=msg}
  appendEntry entry

public
def receiveAuthenticated (sender : Participant) (handle: Nat): Traceful Bytes := do
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.sender = sender)
  return entry.payload



-- definitions like MessageSentAt from Network.lean
@[expose, grind]
public
def authenticatedMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat) :=
  tr.at? i = some ({payload:=bytes, sender, receiver} : TracePart.Exec)

@[expose, simp, grind]
public
def authenticatedMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  exists i, authenticatedMessageSentAt tr sender receiver bytes i

public
theorem authenticatedMessageSent.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → authenticatedMessageSentAt tr1 sender receiver bytes i
    → authenticatedMessageSentAt tr2 sender receiver bytes i
  := by unfold authenticatedMessageSentAt; grind[Trace.at?.mono]

grind_pattern [grind_mono] authenticatedMessageSent.mono =>
tr1 ≤ tr2, authenticatedMessageSentAt tr1 sender receiver bytes i

public
theorem authenticatedMessageSent.mono' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → authenticatedMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length
    → authenticatedMessageSentAt tr1 sender receiver bytes i
  := by unfold authenticatedMessageSentAt; grind[Trace.at?_eq_some_iff]

grind_pattern [grind_mono] authenticatedMessageSent.mono' =>
tr1 ≤ tr2, i < tr1.length, authenticatedMessageSentAt tr1 sender receiver bytes i

public
theorem authenticatedMessage.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2
    → authenticatedMessageSent tr1 sender receiver bytes
    → authenticatedMessageSent tr2 sender receiver bytes
  := by
    unfold authenticatedMessageSent
    have := authenticatedMessageSent.mono tr1 tr2 sender receiver bytes
    grind[authenticatedMessageSent.mono]

grind_pattern [grind_mono] authenticatedMessage.mono =>
tr1 ≤ tr2, authenticatedMessageSent tr1 sender receiver bytes


section AttackerKnows

public
def TracePart.baseAttackerKnows [ExecTrace.Def] : Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows _tr entry msg := entry.payload = msg

public
def Compromise.TracePart.baseAttackerKnows [ExecTrace.Def] : Trace.BaseAttackerKnows.Part Compromise.TracePart.Exec where
  AttackerKnows _tr _entry _msg := False

variable
    [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
    [Trace.BaseAttackerKnows.Has TracePart.baseAttackerKnows]

@[grind .]
public
theorem authenticatedattackerKnows_of_messageSentAt
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : authenticatedMessageSentAt tr sender receiver bytes i
    → bytes.AttackerKnows tr
  := by
    intro h
    simp[authenticatedMessageSentAt] at h
    apply Bytes.AttackerKnows.of_base
    apply Trace.BaseAttackerKnows.intro TracePart.baseAttackerKnows
    . exact h
    . grind[TracePart.baseAttackerKnows]

@[grind .]
public
theorem authenticatedMessageSent_implies_AttackerKnows
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : authenticatedMessageSent tr sender receiver bytes
    → bytes.AttackerKnows tr
  := by
    intro h
    simp[authenticatedMessageSent, authenticatedMessageSentAt] at h
    obtain ⟨ i, h ⟩ := h
    apply Bytes.AttackerKnows.of_base
    apply Trace.BaseAttackerKnows.intro TracePart.baseAttackerKnows
    . exact h
    . grind[TracePart.baseAttackerKnows]

end AttackerKnows


variable [ExecTrace has% Compromise]
omit [Bytes.Def]

public
theorem participantCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantCompromisedAt tr1 participant i → participantCompromisedAt tr2 participant i
  := by unfold participantCompromisedAt; grind

grind_pattern [grind_mono] participantCompromisedAt.mono =>
tr1 ≤ tr2, participantCompromisedAt tr1 participant i


public
theorem participantCompromised.mono
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantCompromised tr1 participant → participantCompromised tr2 participant
    := by unfold participantCompromised participantCompromisedAt; grind

grind_pattern [grind_mono] participantCompromised.mono =>
tr1 ≤ tr2, participantCompromised tr1 participant




end Execution

section Proof

namespace Compromise

public
abbrev TracePart.Proof := TracePart.Exec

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
  Invariant _ _ := True

end Compromise

public
abbrev TracePart.Proof := TracePart.Exec

public
instance: ProofTrace.Part TracePart.Exec TracePart.Proof := ProofTrace.Part.default TracePart.Exec

public
instance: ExecEntryAssociatedWithProofEntry TracePart.Exec TracePart.Proof where


public
class CommunicationInvariants [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] where
  authenticated : ProofTrace → Participant → Participant → Bytes → Prop

  authenticated_mono : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → authenticated tr1 sender receiver payload →
    authenticated tr2 sender receiver payload

grind_pattern [grind_mono] CommunicationInvariants.authenticated_mono =>
tr1 ≤ tr2, CommunicationInvariants.authenticated tr1 sender receiver payload


-- entry invariant
public
instance
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ProofTrace.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]
  : Trace.Invariant.Part TracePart.Proof
where
  Invariant tr entry :=
    -- TODO: use IsWellFormed Bytes.Publishable entry instead?
    Bytes.Publishable entry.payload tr ∧
    (CommunicationInvariants.authenticated tr entry.sender entry.receiver entry.payload ∨ participantCompromised tr.erase entry.sender)

public
theorem authenticatedMessageSentAt_imp_CommunicationInvariants
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]
  [Trace.Invariant.Part Compromise.TracePart.Proof]
  [ExecTrace has% Compromise] [ProofTrace has% Compromise] [Trace.Invariant.Has Compromise.TracePart.Proof]
  [ExecTrace.Has TracePart.Exec] [ProofTrace.Has TracePart.Proof] [Trace.Invariant.Has TracePart.Proof]
  (sender receiver: Participant) (bytes: Bytes)
  (i: Nat)
  (tr: ProofTrace)
  : tr.Invariant →
    authenticatedMessageSentAt tr.erase sender receiver bytes i →
    (CommunicationInvariants.authenticated (tr.prefix i) sender receiver bytes ∨ participantCompromised (tr.erase.prefix i) sender)
:= by
  intro h_inv h_ev
  have := Trace.invariant_at tr i (by grind [authenticatedMessageSentAt]) h_inv
  suffices Trace.Invariant.Part.Invariant (tr.prefix i) ({sender, receiver, payload:=bytes}:TracePart.Exec) by
    simp_all [Trace.Invariant.Part.Invariant]
  rewrite [← Trace.Invariant.Has.invariant_commutes]
  simp [authenticatedMessageSentAt, Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase] at h_ev
  grind

public
instance baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]
  [ExecTrace has% Compromise]
  [ProofTrace has% Compromise]
  [Trace.Invariant.Part Compromise.TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]:
  Trace.publishable_of_baseAttackerKnows.Part TracePart.Proof TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro invBefore AttackerKnows
    simp [Trace.Invariant.Part.Invariant] at invBefore
    simp [TracePart.baseAttackerKnows, ProofTrace.Part.erase] at AttackerKnows
    rw [←AttackerKnows]
    grind

public
instance Compromise.baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Invariants.Def]
  [ExecTrace has% Compromise]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Part Compromise.TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  : Trace.publishable_of_baseAttackerKnows.Part Compromise.TracePart.Proof Compromise.TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro invBefore AttackerKnows
    simp [TracePart.baseAttackerKnows, ProofTrace.Part.erase] at AttackerKnows

@[instance]
theorem compromiseParticipant.proof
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
  : HoareTriple (compromiseParticipant participant) (fun _ => True) (fun _ tr => participantCompromised tr.erase participant )
:= by
  unfold compromiseParticipant
  let entry : Compromise.CommunicationCompromiseEvent := {participant}
  step with ⟨ fun _ => entry⟩ by
    simp[Trace.Invariant.Part.Invariant, ProofTrace.Part.erase]
    grind
  simp[participantCompromised, participantCompromisedAt]
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem?
  have h_at_erase?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  grind


variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]


variable
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof] in

@[instance]
public
theorem sendAuthenticatedAttacker.proof
  [Bytes.Invariants.Lawful]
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
  let entry := ({sender, receiver, payload:=msg} : TracePart.Exec)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]
    grind
  unfold authenticatedMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticated)
  have h_at_erase?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  grind

public
abbrev sendAuthenticated.pre (sender receiver : Participant) (msg: Bytes) (tr : ProofTrace) [Bytes.Invariants.Lawful] : Prop :=
  msg.Publishable tr ∧ CommunicationInvariants.authenticated tr sender receiver msg


@[instance]
public
theorem sendAuthenticated.proof
  [Bytes.Invariants.Lawful]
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
  let entry := ({sender, receiver, payload:=msg} : TracePart.Exec)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]
    grind
  unfold authenticatedMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticated)
  have h_at_erase?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  grind

public
abbrev receiveAuthenticated.post (sender : Participant) (handle: Nat) (msg: Bytes) (tr : ProofTrace) : Prop :=
    msg.Publishable tr ∧ ((∃ receiver', authenticatedMessageSentAt tr.erase sender receiver' msg handle) ∨ participantCompromised tr.erase sender)



@[instance]
public
theorem receiveAuthenticated.proof
  [Bytes.Invariants.Lawful]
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
  have h_entry : ∃ proofEntry:TracePart.Proof,
      entry = ProofTrace.Part.erase proofEntry ∧
      Trace.Invariant.Part.Invariant (tr.prefix handle) proofEntry ∧
      tr.at? handle = some proofEntry := by grind
  have: entry.payload.Publishable tr := by
    simp [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant] at h_entry
    grind
  have entry_at_handle : tr.erase.at? handle = some entry := by
    simp[Trace.at?_eq_some_iff, ProofTrace.Part.erase] at h_entry
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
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
    grind[TracePart.Exec]

end Proof


section Reachability

section

omit [Bytes.Def]

@[expose]
public section

variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec] [ ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof] [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]


def sendAuthenticatedAttacker.transitionSystem: TransitionSystem where
  Input := Participant × Participant × Bytes × Nat
  -- without participantCompromisedAt, cannot show Trace.invariant_of_reachable.Part as easily
  PreCond input tr := input.snd.snd.fst.AttackerKnows tr ∧ participantCompromisedAt tr input.fst input.snd.snd.snd
  step input := ⟨ _, sendAuthenticatedAttacker input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd ⟩

def receiveAuthenticated.transitionSystem: TransitionSystem where
  Input := Participant × Nat
  PreCond _input _tr := True
  step input := ⟨ _, receiveAuthenticated input.fst input.snd ⟩

def compromiseParticipant.transitionSystem: TransitionSystem := .make (fun (participant) => compromiseParticipant participant)

-- analogous to LongTermKeys
def transitionSystem.internal (i:Fin 3) : TransitionSystem := match i with
      | 0 => compromiseParticipant.transitionSystem
      | 1 => receiveAuthenticated.transitionSystem
      | 2 => sendAuthenticatedAttacker.transitionSystem

def transitionSystem : TransitionSystem :=
  .combine transitionSystem.internal

-- required in order to use the individual configs directly
public instance: TransitionSystem.HasStep compromiseParticipant.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 0) (.combine (transitionSystem.internal))
public instance: TransitionSystem.HasStep receiveAuthenticated.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 1) (.combine (transitionSystem.internal))
public instance: TransitionSystem.HasStep sendAuthenticatedAttacker.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 2) (.combine (transitionSystem.internal))

end



-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipant
public
theorem compromiseParticipant.preservesReachability
  [ExecTrace.Def]
  [ExecTrace has% Compromise]
  (config : TransitionSystem)
  [TransitionSystem.Has transitionSystem config]
  (participant : Participant)
  : (compromiseParticipant participant).PreservesReachability config (fun _x => True) (fun i tr => participantCompromisedAt tr participant i) := by
  intro tr h_reach h_pre
  dsimp only[participantCompromisedAt]
  constructor
  . have := TransitionSystem.preservesReachability_step compromiseParticipant.transitionSystem config participant tr h_reach (by trivial)
    exact this.1
  . simp only [compromiseParticipant, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append_length]

public
theorem sendAuthenticatedAttacker.preservesReachability
  [Bytes.Def]
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (config : TransitionSystem)
  [TransitionSystem.Has transitionSystem config]
  (sender receiver : Participant) (msg : Bytes) (comp_handle: Nat)
  : (sendAuthenticatedAttacker sender receiver msg comp_handle).PreservesReachability config (fun tr => msg.AttackerKnows tr ∧ participantCompromisedAt tr sender comp_handle) (fun i tr => authenticatedMessageSentAt tr sender receiver msg i) := by
  intro tr h_reach h_pre
  dsimp only[authenticatedMessageSentAt]
  constructor
  . have := TransitionSystem.preservesReachability_step sendAuthenticatedAttacker.transitionSystem config (sender, receiver, msg, comp_handle) tr h_reach h_pre
    exact this.1
  . simp only [sendAuthenticatedAttacker, appendEntry, Traceful.run_bind, Traceful.run_mk]
    grind[Trace.at?_append_length]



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
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  [Trace.publishable_of_baseAttackerKnows.Proof] [Bytes.publishable_of_attackerKnows.Proof]

public instance: Trace.invariant_of_reachable.Part compromiseParticipant.transitionSystem where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipant.proof participant).pf
    unfold Triple at *
    unfold compromiseParticipant.transitionSystem
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: Trace.invariant_of_reachable.Part receiveAuthenticated.transitionSystem where
  pf input := by
    have ⟨ sender, handle ⟩ := input
    apply HoareTriple.mk
    let pf := (receiveAuthenticated.proof sender handle).pf
    unfold Triple at *
    unfold receiveAuthenticated.transitionSystem
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.publishable_of_attackerKnows]

public instance: Trace.invariant_of_reachable.Part sendAuthenticatedAttacker.transitionSystem where
  pf input := by
    have ⟨ sender, receiver, payload, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (sendAuthenticatedAttacker.proof sender receiver payload comp_handle).pf
    unfold Triple at *
    unfold sendAuthenticatedAttacker.transitionSystem
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.publishable_of_attackerKnows]

public instance: ∀ i, Trace.invariant_of_reachable.Part (transitionSystem.internal i)
  | 0 => inferInstanceAs <| Trace.invariant_of_reachable.Part compromiseParticipant.transitionSystem
  | 1 => inferInstanceAs <| Trace.invariant_of_reachable.Part receiveAuthenticated.transitionSystem
  | 2 => inferInstanceAs <| Trace.invariant_of_reachable.Part sendAuthenticatedAttacker.transitionSystem

public instance: Trace.invariant_of_reachable.Part (transitionSystem) := inferInstanceAs (Trace.invariant_of_reachable.Part (.combine transitionSystem.internal))

end


end Reachability

end DY.Communication.Authenticated
