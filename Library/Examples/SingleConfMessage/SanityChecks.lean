module

import DY.Meta
import DY.Meta.Utils
public import Library.Examples.SingleConfMessage.Specification
public import Library.Examples.SingleConfMessage.SecurityTheorems
import Library.Examples.SingleConfMessage.Instance
public meta import Library.Examples.SingleConfMessage.Instance

import all DyleanExtensions.Bytes.AttackerKnowledge
import all DyleanExtensions.Trace.BaseAttackerKnowledge
import all DY.Misc.Fixpoint

import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState

import all DyleanExtensions.Manipulation

public import Library.Communication

namespace DY.Example.SingleConfMessage

abbrev alice := "Alice"
abbrev bob := "Bob"
abbrev msg : Bytes := Literal.literalToBytes "evil message".toByteArray

section honest

def honestProtocolRun: Traceful Unit := do
  -- alice prepares msg for bob
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let _ ← receive_message alice bob j
  return ()

#guard (honestProtocolRun.run Trace.empty).fst = some ()

def honestProtocolRun_trace := (honestProtocolRun.run Trace.empty).snd.val

theorem honestProtocolRun_preservesReachability
  : honestProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold honestProtocolRun

  intro tr reach _
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step prepare_message.transitionSystem _ (alice, bob)
  . assumption
  . assumption

  intro i tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step send_message.transitionSystem _ (alice, bob, i)
  . assumption
  . assumption

  intro j tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step receive_message.transitionSystem _ (alice, bob, j)
  . assumption
  . assumption

  intro j tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom.pure
  grind
  grind

theorem honestProtocolRun_properties:
  let tr := (honestProtocolRun.run Trace.empty).snd.val
  tr.Reachable transitionSystem ∧
  ∃ (tr1 tr2 : Nat) (msg : single_message),
  tr1 ≤ tr2
  ∧ tr.EventLoggedAt (single_message_send_event.mk alice bob msg) tr1
  ∧ tr.EventLoggedAt (single_message_receive_event.mk bob msg) tr2
  ∧ ¬ msg.payload.AttackerKnows tr
  := by
    intro tr
    have h_reach : tr.Reachable transitionSystem := by
      apply Traceful.reachable_of_preservesReachability honestProtocolRun_preservesReachability
      grind
    have h_post := by
      apply Traceful.PreservesReachability_to_Post honestProtocolRun_preservesReachability
      grind
    refine ⟨ h_reach, ?_ ⟩
    simp only[Trace.eventLoggedAt_iff_eventAt?_eq_some]
    let witness := match (Trace.eventAt? single_message_send_event 1 tr) with
       | some event => event.msg
       | none => single_message.mk Comparse.BytesLike.empty
    have h_witness : Trace.EventLoggedAt (single_message_send_event.mk alice bob witness) 1 tr := by
      simp[Trace.eventLoggedAt_iff_eventAt?_eq_some]
      native_decide
    refine ⟨ 1, 4, witness, ?_, ?_ ⟩
    . trivial
    have h_not_knows : ¬ witness.payload.AttackerKnows tr := by
      apply message_confidentiality'
      . assumption
      . exact h_witness
      -- cannot simply native_decide on ¬ tr.EventLogged ...
      . have : tr.length = 6 := by native_decide
        rw[not_or]
        refine ⟨?_,?_⟩
        . simp[Communication.Confidential.participantCompromised, Communication.Confidential.participantCompromisedAt]
          -- QUESTION: restrict x to 0..5 using trace length. Then native decide on each
          sorry
        rw[not_or];
        repeat rw[not_exists];
        constructor
        . intro part
          rw[not_exists]; intro receiver
          simp[PersistentLocalState.LocalStateCompromised]
          sorry
        . intro part
          simp[PersistentLocalState.LocalStateCompromised]
          sorry
    refine ⟨ ?_, ?_, ?_ ⟩
    native_decide
    native_decide
    grind

#print axioms honestProtocolRun_properties

end honest




section compromised

def compromisedProtocolRun : Traceful Bytes := do
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let c ← Communication.Confidential.compromiseParticipant bob
  let msg' ← Communication.Confidential.receiveConfidentialAttacker alice bob j c
  let _ ← receive_message alice bob j
  return msg'

def compromised_trace := (compromisedProtocolRun.run Trace.empty).snd.val
#eval compromised_trace

#guard (compromisedProtocolRun.run Trace.empty).fst.isSome

theorem compromisedProtocolRun_preservesReachability
  : compromisedProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold compromisedProtocolRun
  intro tr tr_inv _

  -- prepare_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step prepare_message.transitionSystem _ (alice,bob)
  . assumption
  . assumption
  intro i tr post tr_inv le
  -- let ⟨msg', post⟩ := post

  -- send_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step send_message.transitionSystem _ (alice,bob,i)
  -- . apply send_message.preservesReachability _ alice bob i
  . assumption
  . assumption
  intro j tr post tr_inv le

  -- compromiseParticipant
  apply Traceful.PreservesReachabilityFrom.bind
  -- . apply Communication.Confidential.compromiseParticipant.preservesReachability _ (bob)
  . apply TransitionSystem.preservesReachability_step Communication.Confidential.compromiseParticipant.transitionSystem _ bob
  . assumption
  . assumption
  intro c tr post tr_inv le

  -- receiveConfidential
  apply Traceful.PreservesReachabilityFrom.bind
  -- . apply Communication.Confidential.receiveConfidentialAttacker.preservesReachability transitionSystem alice bob j
  . apply TransitionSystem.preservesReachability_step Communication.Confidential.receiveConfidentialAttacker.transitionSystem _ (alice, bob, j, c)
  . assumption
  . assumption
  intro msg_bytes tr post tr_inv le

  -- receive_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step receive_message.transitionSystem _ (alice, bob, j)
  . assumption
  . assumption
  intro k tr post tr_inv le

  apply Traceful.PreservesReachabilityFrom.pure
  . grind
  . trivial

theorem compromisedProtocolRun_properties:
  let tr := (compromisedProtocolRun.run Trace.empty).snd.val
  let bytes := (compromisedProtocolRun.run Trace.empty).fst.get (by native_decide)
  tr.Reachable transitionSystem ∧
  ∃ (tr1 tr2 : Nat),
    Communication.Confidential.confidentialMessageSentAt tr alice bob bytes tr1
    ∧ Communication.Confidential.participantCompromisedAt tr bob tr2
    ∧ bytes.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability compromisedProtocolRun_preservesReachability
      grind
    have post := Traceful.PreservesReachability_to_Post compromisedProtocolRun_preservesReachability
    simp at post

    let bytes := (compromisedProtocolRun.run Trace.empty).fst.get (by native_decide)
    have : Communication.Confidential.confidentialMessageSentAt tr alice bob bytes 3 := by
      simp[Communication.Confidential.confidentialMessageSentAt]
      native_decide
    have : Communication.Confidential.participantCompromisedAt tr bob 4 := by
      simp[Communication.Confidential.participantCompromisedAt]
      native_decide
    have : bytes.AttackerKnows tr := by
      sorry
      -- apply Communication.Confidential.confidentialMessageSentAt_participantCompromisedAt_implies_AttackerKnows
      -- . assumption
      -- . native_decide
      -- . assumption
    grind
    done

#print axioms compromisedProtocolRun_properties

end compromised


















section compromised_after_send

def compromised_after_sendProtocolRun : Traceful Bytes := do
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let c ← Communication.Confidential.compromiseParticipant bob
  let msg' ← Communication.Confidential.receiveConfidentialAttacker alice bob j c
  let _ ← receive_message alice bob j
  return msg'

def compromised_after_send_trace := (compromised_after_sendProtocolRun.run Trace.empty).snd.val
#eval compromised_after_send_trace

#guard (compromised_after_sendProtocolRun.run Trace.empty).fst.isSome

theorem compromised_after_sendProtocolRun_preservesReachability
  : compromised_after_sendProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold compromised_after_sendProtocolRun
  intro tr tr_inv _

  -- prepare_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step prepare_message.transitionSystem _ (alice,bob)
  . assumption
  . assumption
  intro i tr post tr_inv le

  -- send_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step send_message.transitionSystem _ (alice,bob,i)
  . assumption
  . assumption
  intro j tr post tr_inv le

  -- compromiseParticipant
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step Communication.Confidential.compromiseParticipant.transitionSystem _ (bob)
  . assumption
  . assumption
  intro c tr post tr_inv le

  -- receiveConfidential
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step Communication.Confidential.receiveConfidentialAttacker.transitionSystem _ (alice,bob,j,c)
  . assumption
  . assumption
  intro msg_bytes tr post tr_inv le

  -- receive_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step receive_message.transitionSystem _ (alice, bob, j)
  . assumption
  . assumption
  intro k tr post tr_inv le

  apply Traceful.PreservesReachabilityFrom.pure
  . grind
  . trivial

theorem compromised_after_sendProtocolRun_properties:
  let tr := (compromisedProtocolRun.run Trace.empty).snd.val
  let bytes := (compromisedProtocolRun.run Trace.empty).fst.get (by native_decide)
  tr.Reachable transitionSystem ∧
  ∃ (tr1 tr2 : Nat),
    Communication.Confidential.confidentialMessageSentAt tr alice bob bytes tr1
    ∧ Communication.Confidential.participantCompromisedAt tr bob tr2
    ∧ bytes.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability compromisedProtocolRun_preservesReachability
      grind
    have post := Traceful.PreservesReachability_to_Post compromisedProtocolRun_preservesReachability
    simp at post

    let bytes := (compromisedProtocolRun.run Trace.empty).fst.get (by native_decide)
    have : Communication.Confidential.confidentialMessageSentAt tr alice bob bytes 3 := by
      simp[Communication.Confidential.confidentialMessageSentAt]
      native_decide
    have : Communication.Confidential.participantCompromisedAt tr bob 4 := by
      simp[Communication.Confidential.participantCompromisedAt]
      native_decide
    have : bytes.AttackerKnows tr := by
      sorry
      -- apply Communication.Confidential.confidentialMessageSentAt_participantCompromisedAt_implies_AttackerKnows
      -- . assumption
      -- . native_decide
      -- . assumption
    grind
    done

#print axioms compromisedProtocolRun_properties

end compromised_after_send






















section honest_from_attacker

def honest_from_attackerProtocolRun : Traceful Unit := do
  -- attacker prepared msg for bob
  let j ← Communication.Confidential.sendConfidentialAttacker alice bob msg
  let _ ← receive_message alice bob j
  return ()

#guard (honest_from_attackerProtocolRun.run Trace.empty).fst = some ()

def honest_from_attacker_trace := (honest_from_attackerProtocolRun.run Trace.empty).snd.val
#eval honest_from_attacker_trace

theorem honest_from_attackerProtocolRun_preservesReachability
  : honest_from_attackerProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold honest_from_attackerProtocolRun
  intro i tr tr_inv

  -- sendConfidentialAttacker
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step Communication.Confidential.sendConfidentialAttacker.transitionSystem _ (alice, bob, msg)
  . assumption
  . unfold Communication.Confidential.sendConfidentialAttacker.transitionSystem
    grind[Literal.attackerKnows_literalToBytes]
  intro j tr post tr_inv le

  -- receive_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step receive_message.transitionSystem _ (alice, bob, j)
  . assumption
  . unfold receive_message.transitionSystem
    simp

  intro j tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom.pure
  . grind
  . grind

theorem honest_from_attackerProtocolRun_properties
  [DecidableEq Bytes]
: let tr := (honest_from_attackerProtocolRun.run Trace.empty).snd.val
  tr.Reachable transitionSystem ∧
  ∃ (tr1 : Nat),
  Communication.Confidential.confidentialMessageSentAt tr alice bob msg tr1
  ∧ msg.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability honest_from_attackerProtocolRun_preservesReachability
      grind
    refine ⟨ 0, ⟨ ?_, ?_ ⟩ ⟩
    . simp only[Communication.Confidential.confidentialMessageSentAt]
      native_decide
    . grind[Literal.attackerKnows_literalToBytes]

#print axioms honest_from_attackerProtocolRun_properties

end honest_from_attacker






end DY.Example.SingleConfMessage
