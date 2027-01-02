module

public import Library.Communication.AuthenticatedConfidential.Core
import all Library.Communication.AuthenticatedConfidential.Core
public import Library.Communication.AuthenticatedConfidential.Api
import all Library.Communication.AuthenticatedConfidential.Api
public import Library.Communication.AuthenticatedConfidential.Proof
import all Library.Communication.AuthenticatedConfidential.Proof

namespace DY.Communication.AuthenticatedConfidential


variable [Bytes.Def]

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
def compromiseMessageConfidentiality.transitionSystem: TransitionSystem := .make (fun (part, nonce) => compromiseMessageConfidentiality part nonce)

end


public section
variable [ExecTrace.Def] [ExecTrace has% Compromise]
omit [Bytes.Def]

-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipantAuthentication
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
    (fun i tr => authenticatedConfidentialMessageSentByAttackerAt tr sender receiver bytes i) := by
  intro tr h_reach h_pre

  constructor
  . have := TransitionSystem.preservesReachability_step sendAuthenticatedConfidentialAttacker.transitionSystem config (sender, receiver, bytes, comp_handle) tr h_reach (by grind[sendAuthenticatedConfidentialAttacker.transitionSystem])
    exact this.1
  . simp only [sendAuthenticatedConfidentialAttacker, authenticatedConfidentialMessageSentByAttackerAt, appendEntry, getEntryExtended, Traceful.run_bind, Traceful.run_mk]
    grind[Trace.at?_append_length]

theorem receiveAuthenticatedConfidentialAttacker.preservesReachability
  [Bytes.Def]
  [ExecTrace.Has TracePart.Exec]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (config : TransitionSystem)
  (sender receiver : Participant) (handle comp_handle: Nat)
  : (receiveAuthenticatedConfidentialAttacker sender receiver handle comp_handle).PreservesReachability config
    (fun _tr => True) -- participantConfidentialityCompromisedAt tr receiver comp_handle ∧ comp_handle.succ < tr.length)

    -- PROBLEM: we could only show that the message is publishable for any proof trace.
    -- AttackerKnows would require reference to the Network messages that publish it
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

    have sent_at :
      authenticatedConfidentialMessageSentAt tr entry.sender entry.receiver entry.payload handle ∨
      authenticatedConfidentialMessageSentByAttackerAt tr entry.sender entry.receiver entry.payload handle
    := by
      cases h:entry.info.from_attacker
      . left
        grind[TracePart.Exec, TransferInfo]
      . right
        grind[TracePart.Exec, TransferInfo]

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
def transitionSystem.internal (i:Fin 5) : TransitionSystem := match i with
  | 0 => compromiseParticipantAuthentication.transitionSystem
  | 1 => compromiseParticipantConfidentiality.transitionSystem
  | 2 => compromiseMessageConfidentiality.transitionSystem
  | 3 => receiveAuthenticatedConfidentialAttacker.transitionSystem
  | 4 => sendAuthenticatedConfidentialAttacker.transitionSystem


@[expose]
def transitionSystem : TransitionSystem :=
  .combine transitionSystem.internal


-- required in order to use the individual configs directly
instance: TransitionSystem.HasStep compromiseParticipantAuthentication.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 0) (.combine (transitionSystem.internal))
instance: TransitionSystem.HasStep compromiseParticipantConfidentiality.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 1) (.combine (transitionSystem.internal))
instance: TransitionSystem.HasStep compromiseMessageConfidentiality.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 2) (.combine (transitionSystem.internal))
instance: TransitionSystem.HasStep receiveAuthenticatedConfidentialAttacker.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 3) (.combine (transitionSystem.internal))
instance: TransitionSystem.HasStep sendAuthenticatedConfidentialAttacker.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 4) (.combine (transitionSystem.internal))


variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% Network]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace has% Compromise]
  [ProofTrace has% Network]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant has% Compromise]
  [Trace.Invariant has% Network]
  [Trace.BaseAttackerKnows.Def]
  [Trace.publishable_of_baseAttackerKnows.Proof]
  [Bytes.publishable_of_attackerKnows.Proof]

instance: Trace.invariant_of_reachable.Part compromiseParticipantAuthentication.transitionSystem where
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

instance: Trace.invariant_of_reachable.Part compromiseParticipantConfidentiality.transitionSystem where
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

instance: Trace.invariant_of_reachable.Part compromiseMessageConfidentiality.transitionSystem where
  pf input := by
    let ⟨ participant, nonce ⟩  := input
    apply HoareTriple.mk
    let pf := (compromiseMessageConfidentiality.proof participant nonce).pf
    unfold Triple at *
    unfold compromiseMessageConfidentiality.transitionSystem
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

instance: Trace.invariant_of_reachable.Part receiveAuthenticatedConfidentialAttacker.transitionSystem where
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

instance: Trace.invariant_of_reachable.Part sendAuthenticatedConfidentialAttacker.transitionSystem where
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

instance: ∀ i, Trace.invariant_of_reachable.Part (transitionSystem.internal i)
  | 0 => inferInstanceAs <| Trace.invariant_of_reachable.Part compromiseParticipantAuthentication.transitionSystem
  | 1 => inferInstanceAs <| Trace.invariant_of_reachable.Part compromiseParticipantConfidentiality.transitionSystem
  | 2 => inferInstanceAs <| Trace.invariant_of_reachable.Part compromiseMessageConfidentiality.transitionSystem
  | 3 => inferInstanceAs <| Trace.invariant_of_reachable.Part receiveAuthenticatedConfidentialAttacker.transitionSystem
  | 4 => inferInstanceAs <| Trace.invariant_of_reachable.Part sendAuthenticatedConfidentialAttacker.transitionSystem

instance: Trace.invariant_of_reachable.Part (transitionSystem) := inferInstanceAs (Trace.invariant_of_reachable.Part (.combine transitionSystem.internal))

end


end Reachability
