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
  : honestProtocolRun.PreservesReachability reachability (fun _ => True) (fun _ _ => True)
:= by
  unfold honestProtocolRun

  intro tr reach _
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base prepare_message.reachability _ (alice, bob)
  . assumption
  . assumption

  intro i tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base send_message.reachability _ (alice, bob, i)
  . assumption
  . assumption

  intro j tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base receive_message.reachability _ (alice, bob, j)
  . assumption
  . assumption

  intro j tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom_pure
  grind
  grind

theorem honestProtocolRun_properties:
  let tr := (honestProtocolRun.run Trace.empty).snd.val
  tr.Reachable reachability ∧
  ∃ (tr1 tr2 : Nat) (msg : single_message),
  tr1 ≤ tr2
  ∧ tr.EventLoggedAt (single_message_send_event.mk alice bob msg) tr1
  ∧ tr.EventLoggedAt (single_message_receive_event.mk alice bob msg) tr2
  ∧ ¬ msg.payload.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.PreservesReachability_to_Reachable honestProtocolRun_preservesReachability
      grind
    simp only[DY.Trace.EventLoggedAt_eq_getEventAt]
    let witness := match (Trace.getEventAt single_message_send_event 1 tr) with
       | some event => event.msg
       | none => single_message.mk Comparse.BytesLike.empty
    refine ⟨ 1, 4, witness, ?_, ?_ ⟩
    trivial
    refine ⟨ ?_, ?_, ?_ ⟩
    native_decide
    native_decide
    unfold Bytes.AttackerKnows
    let f := Fixpoint.mkLeastFixpoint (Bytes.AttackerKnows.attackerKnowledge tr).pred
    sorry
    --grind

#print axioms honestProtocolRun_properties

end honest




section compromised

def compromisedProtocolRun : Traceful Bytes := do
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let c ← Communication.AuthenticatedConfidential.compromiseParticipantConfidentiality bob
  let msg' ← Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker alice bob j c
  let _ ← receive_message alice bob j
  return msg'

def compromised_trace := (compromisedProtocolRun.run Trace.empty).snd.val
#eval traceToStr compromised_trace

#guard (compromisedProtocolRun.run Trace.empty).fst.isSome

theorem compromisedProtocolRun_preservesReachability
  : compromisedProtocolRun.PreservesReachability reachability (fun _ => True) (fun _ _ => True)
:= by
  unfold compromisedProtocolRun
  intro tr tr_inv _

  -- prepare_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base prepare_message.reachability _ (alice, bob)
  . assumption
  . assumption
  intro i tr post tr_inv le

  -- send_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base send_message.reachability _ (alice, bob, i)
  . assumption
  . assumption
  intro j tr post tr_inv le

  -- compromiseParticipant
  apply Traceful.PreservesReachabilityFrom_bind
  -- . apply Traceful.PreservesReachability_base Communication.AuthenticatedConfidential.compromiseParticipantConfidentiality.reachability _ (bob)
  . apply Communication.AuthenticatedConfidential.compromiseParticipantConfidentiality.preservesReachability _ (bob)
  . assumption
  . assumption
  intro c tr post tr_inv le

  -- receiveAuthenticatedConfidential
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker.reachability _ (alice, bob, j, c)
  . assumption
  . assumption
  intro msg' tr post tr_inv le

  -- receive_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base receive_message.reachability _ (alice, bob, j)
  . assumption
  . assumption
  intro j tr post tr_inv le

  apply Traceful.PreservesReachabilityFrom_pure
  . grind
  . trivial
  done

theorem compromisedProtocolRun_properties:
  let tr := (compromisedProtocolRun.run Trace.empty).snd.val
  let bytes := (compromisedProtocolRun.run Trace.empty).fst.get (by native_decide)
  tr.Reachable reachability ∧
  ∃ (tr1 : Nat),
    Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt tr alice bob bytes tr1
    ∧ bytes.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.PreservesReachability_to_Reachable compromisedProtocolRun_preservesReachability
      grind
    refine ⟨ 3, ?_, ?_ ⟩
    . simp[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
      native_decide
    . let bytes := (compromisedProtocolRun.run Trace.empty).fst.get (by native_decide)
      apply Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt_participantCompromisedAt_implies_attackerKnows tr alice bob bytes 3 4
      . simp[Communication.AuthenticatedConfidential.participantConfidentialityCompromisedAt]
        native_decide
      . simp[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
        native_decide


    done

#print axioms compromisedProtocolRun_properties

end compromised

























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
  : compromised_from_attackerProtocolRun.PreservesReachability reachability (fun _ => True) (fun _ _ => True)
:= by
  unfold compromised_from_attackerProtocolRun
  intro i tr tr_inv

  -- compromiseParticipant
  apply Traceful.PreservesReachabilityFrom_bind
  -- . apply Traceful.PreservesReachability_base Communication.AuthenticatedConfidential.compromiseParticipantAuthentication.reachability _ (alice)
  . apply Communication.AuthenticatedConfidential.compromiseParticipantAuthentication.preservesReachability _ (alice)
  . assumption
  . assumption
  intro c tr post tr_inv le

  -- sendAuthenticatedConfidentialAttacker
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base Communication.AuthenticatedConfidential.sendAuthenticatedConfidentialAttacker.reachability _ (alice,bob,msg,c)
  . assumption
  . have := Literal.attacker_knows_literalToBytes "evil message".toByteArray tr
    exact this
  intro j tr post tr_inv le

  -- receiveAuthenticatedConfidential
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base receive_message.reachability _ (alice, bob, j)
  . assumption
  . unfold receive_message.reachability
    simp

  intro j tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom_pure
  . grind
  . grind
  done

theorem compromised_from_attackerProtocolRun_properties:
  let tr := (compromised_from_attackerProtocolRun.run Trace.empty).snd.val
  tr.Reachable reachability ∧
  (∃ (tr1 : Nat), Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt tr alice bob msg tr1) ∧
  (∃ (tr2 : Nat), tr.EventLoggedAt ({sender:=alice, receiver:=bob, msg:={payload:=msg}} : single_message_receive_event) tr2)
  ∧ msg.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.PreservesReachability_to_Reachable compromised_from_attackerProtocolRun_preservesReachability
      grind
    simp only[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
    constructor
    . refine ⟨ 1, ?_ ⟩
      native_decide
    constructor
    . refine ⟨ 2, ?_ ⟩
      simp[Trace.EventLoggedAt]
      -- QUESTION: requires DecidableEq ProtocolEvent.ExecEntryT
      -- native_decide
      sorry
    . grind[Literal.attacker_knows_literalToBytes]

#print axioms compromised_from_attackerProtocolRun_properties

end compromised_from_attacker






end DY.Example.SingleAuthConfMessage
