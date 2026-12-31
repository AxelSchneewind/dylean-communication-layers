module

import DY.Meta
import DY.Meta.Utils
public import Library.Examples.SingleAuthConfMessage.Specification
public import Library.Examples.SingleAuthConfMessage.SecurityTheorems
import Library.Examples.SingleAuthConfMessage.Instance
public meta import Library.Examples.SingleAuthConfMessage.Instance

import all Library.Communication.AuthenticatedConfidential

public meta import Library.Examples.SingleAuthConfMessage.Printing

import all DY.Actions.ProtocolEvent
import all DyleanExtensions.Actions.ProtocolEvent

import all DY.Bytes.AttackerKnowledge
import all DY.Misc.Fixpoint

-- for formatting
public import Init.Data.Format.Basic

public import Library.Communication

namespace DY.Example.SingleAuthConfMessage

abbrev alice := "Alice"
abbrev bob := "Bob"
abbrev msg_string := "evil message"
abbrev msg : Bytes := Literal.literalToBytes msg_string.toByteArray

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
  ∧ tr.EventLoggedAt (single_message_receive_event.mk alice bob msg) tr2
  ∧ ¬ msg.payload.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability honestProtocolRun_preservesReachability
      grind
    simp only[Trace.eventLoggedAt_iff_eventAt?_eq_some]
    let witness := match (Trace.eventAt? single_message_send_event 1 tr) with
       | some event => event.msg
       | none => single_message.mk Comparse.BytesLike.empty
    refine ⟨ 1, 4, witness, ?_, ?_ ⟩
    trivial
    refine ⟨ ?_, ?_, ?_ ⟩
    native_decide
    native_decide
    simp[Bytes.AttackerKnows]
    sorry
    --grind

#print axioms honestProtocolRun_properties

end honest




section compromisedConfidentiality

-- send -> compromise -> receive
def compromisedConfidentialityProtocolRun : Traceful Bytes := do
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let c ← Communication.AuthenticatedConfidential.compromiseParticipantConfidentiality bob
  let msg' ← Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker alice bob j c
  let _ ← receive_message alice bob j
  return msg'

def compromisedConfidentiality_trace := (compromisedConfidentialityProtocolRun.run Trace.empty).snd.val
#eval compromisedConfidentiality_trace

#guard (compromisedConfidentialityProtocolRun.run Trace.empty).fst.isSome

theorem compromisedConfidentialityProtocolRun_preservesReachability
  : compromisedConfidentialityProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold compromisedConfidentialityProtocolRun
  intro tr tr_inv _

  -- prepare_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step prepare_message.transitionSystem _ (alice, bob)
  . assumption
  . assumption
  intro i tr post tr_inv le

  -- send_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step send_message.transitionSystem _ (alice, bob, i)
  . assumption
  . assumption
  intro j tr post tr_inv le

  -- compromiseParticipant
  apply Traceful.PreservesReachabilityFrom.bind
  -- . apply TransitionSystem.preservesReachability_step Communication.AuthenticatedConfidential.compromiseParticipantConfidentiality.transitionSystem _ (bob)
  . apply Communication.AuthenticatedConfidential.compromiseParticipantConfidentiality.preservesReachability _ (bob)
  . assumption
  . assumption
  intro c tr post tr_inv le

  -- receiveAuthenticatedConfidential
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker.transitionSystem _ (alice, bob, j, c)
  . assumption
  . assumption
  intro msg' tr post tr_inv le

  -- receive_message
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step receive_message.transitionSystem _ (alice, bob, j)
  . assumption
  . assumption
  intro j tr post tr_inv le

  apply Traceful.PreservesReachabilityFrom.pure
  . grind
  . trivial
  done

theorem compromisedConfidentialityProtocolRun_properties:
  let tr := (compromisedConfidentialityProtocolRun.run Trace.empty).snd.val
  let bytes := (compromisedConfidentialityProtocolRun.run Trace.empty).fst.get (by native_decide)
  tr.Reachable transitionSystem ∧
  ∃ (tr1 : Nat),
    Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt tr alice bob bytes tr1
    ∧ bytes.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability compromisedConfidentialityProtocolRun_preservesReachability
      grind
    refine ⟨ 3, ?_, ?_ ⟩
    . simp[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
      exists 3
      native_decide
    . let bytes := (compromisedConfidentialityProtocolRun.run Trace.empty).fst.get (by native_decide)
      -- bytes were put onto network
      apply Trace.attackerKnows_of_messageSentAt _ _ 5
      -- QUESTION: cannot native_decide on MessageSentAt
      -- rw[Trace.MessageSentAt]
      -- native_decide
      sorry


    done

#print axioms compromisedConfidentialityProtocolRun_properties

end compromisedConfidentiality

























section compromised_from_attacker

def compromised_from_attackerProtocolRun : Traceful Unit := do
  let c ← Communication.AuthenticatedConfidential.compromiseParticipantAuthentication alice
  let j ← Communication.AuthenticatedConfidential.sendAuthenticatedConfidentialAttacker alice bob msg c
  let _ ← receive_message alice bob j
  return ()

#guard (compromised_from_attackerProtocolRun.run Trace.empty).fst = some ()

def compromised_from_attacker_trace := (compromised_from_attackerProtocolRun.run Trace.empty).snd.val
#eval (traceToStr compromised_from_attacker_trace)

theorem compromised_from_attackerProtocolRun_preservesReachability
  : compromised_from_attackerProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold compromised_from_attackerProtocolRun
  intro i tr tr_inv

  -- compromiseParticipant
  apply Traceful.PreservesReachabilityFrom.bind
  -- . apply TransitionSystem.preservesReachability_step Communication.AuthenticatedConfidential.compromiseParticipantAuthentication.transitionSystem _ (alice)
  . apply Communication.AuthenticatedConfidential.compromiseParticipantAuthentication.preservesReachability _ (alice)
  . assumption
  . assumption
  intro c tr post tr_inv le

  -- sendAuthenticatedConfidentialAttacker
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step Communication.AuthenticatedConfidential.sendAuthenticatedConfidentialAttacker.transitionSystem _ (alice,bob,msg,c)
  . assumption
  . have := Literal.attackerKnows_literalToBytes "evil message".toByteArray tr
    exact this
  intro j tr post tr_inv le

  -- receiveAuthenticatedConfidential
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step receive_message.transitionSystem _ (alice, bob, j)
  . assumption
  . unfold receive_message.transitionSystem
    simp

  intro j tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom.pure
  . grind
  . grind
  done

theorem compromised_from_attackerProtocolRun_properties:
  let tr := (compromised_from_attackerProtocolRun.run Trace.empty).snd.val
  tr.Reachable transitionSystem ∧
  (∃ (tr1 : Nat), Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentByAttackerAt tr alice bob msg tr1) ∧
  (∃ (tr2 : Nat), tr.EventLoggedAt ({sender:=alice, receiver:=bob, msg:={payload:=msg}} : single_message_receive_event) tr2)
  ∧ msg.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability compromised_from_attackerProtocolRun_preservesReachability
      grind
    simp only[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentByAttackerAt]
    constructor
    . refine ⟨ 1, 1, ?_ ⟩
      native_decide
    constructor
    . refine ⟨ 2, ?_ ⟩
      simp[Trace.EventLoggedAt]
      native_decide
    . grind[Literal.attackerKnows_literalToBytes]

#print axioms compromised_from_attackerProtocolRun_properties

end compromised_from_attacker






end DY.Example.SingleAuthConfMessage
