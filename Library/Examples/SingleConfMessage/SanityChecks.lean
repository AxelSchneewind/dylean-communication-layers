module

import DY.Meta
import DY.Meta.Utils
public import Library.Examples.SingleConfMessage.Specification
public import Library.Examples.SingleConfMessage.SecurityTheorems
import Library.Examples.SingleConfMessage.Instance
public meta import Library.Examples.SingleConfMessage.Instance

import all DY.Bytes.AttackerKnowledge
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
  ∧ tr.EventLoggedAt (single_message_receive_event.mk bob msg) tr2
  ∧ ¬ msg.payload.AttackerKnows tr
  := by
    intro tr
    have h_reach : tr.Reachable reachability := by
      apply Traceful.PreservesReachability_to_Reachable honestProtocolRun_preservesReachability
      grind
    have h_post := by
      apply Traceful.PreservesReachability_to_Post honestProtocolRun_preservesReachability
      grind
    refine ⟨ h_reach, ?_ ⟩
    simp only[DY.Trace.EventLoggedAt_eq_getEventAt]
    let witness := match (Trace.getEventAt single_message_send_event 1 tr) with
       | some event => event.msg
       | none => single_message.mk Comparse.BytesLike.empty
    have h_witness : Trace.EventLoggedAt (single_message_send_event.mk alice bob witness) 1 tr := by
      simp[Trace.EventLoggedAt_eq_getEventAt]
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
          sorry
        rw[not_exists]; intro s
        rw[not_exists]; intro r
        rw[not_or]

        refine ⟨?_,?_⟩
        . simp[PersistentLocalState.LocalStateCompromised, PersistentGlobalState.GlobalStateCompromised, Trace.EventLogged]
          intro x
          sorry
        . sorry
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
  let _ ← Communication.Confidential.compromiseParticipant bob
  let msg' ← Communication.Confidential.receiveConfidential alice bob j
  let _ ← receive_message alice bob j
  return msg'

def compromised_trace := (compromisedProtocolRun.run Trace.empty).snd.val
#eval compromised_trace

#guard (compromisedProtocolRun.run Trace.empty).fst.isSome

theorem compromisedProtocolRun_preservesReachability
  : compromisedProtocolRun.PreservesReachability reachability (fun _ => True) (fun m tr => m.AttackerKnows tr)
:= by
  unfold compromisedProtocolRun
  intro tr tr_inv _

  -- prepare_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply prepare_message.preservesReachability _ alice bob
  . assumption
  . assumption
  intro i tr post tr_inv le
  obtain ⟨msg', event⟩ := post

  -- send_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply send_message.preservesReachability _ alice bob msg' i msg'.payload
  . assumption
  . grind
  intro j tr post tr_inv le

  -- compromiseParticipant
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Communication.Confidential.compromiseParticipant.preservesReachability _ (bob)
  . assumption
  . assumption
  intro _ tr post tr_inv le

  -- -- cannot use this as the last statement?
  -- receiveConfidential
  apply Traceful.PreservesReachabilityFrom_bind
  -- . apply Traceful.PreservesReachability_base Communication.Confidential.receiveConfidential.reachability _ (alice, bob, j)
  . apply Communication.Confidential.receiveConfidential.preservesReachability reachability alice bob j
  . assumption
  . grind
  intro msg_bytes tr post tr_inv le

  -- receive_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base receive_message.reachability _ (alice, bob, j)
  . assumption
  . assumption
  intro k tr post tr_inv le

  apply Traceful.PreservesReachabilityFrom_pure
  . grind
  . have comp : Communication.Confidential.participantCompromised tr bob := by
      grind[Communication.Confidential.participantCompromised_le]
    have sent : Communication.Confidential.confidentialMessageSentAt tr alice bob msg_bytes j := by
      grind[Communication.Confidential.confidentialMessageSentAt_le]
    have sent : Communication.Confidential.confidentialMessageSent tr alice bob msg_bytes := by
      simp[Communication.Confidential.confidentialMessageSent]
      refine ⟨j, ?_⟩
      exact sent
    apply Communication.Confidential.confidentialMessageSent_participantCompromised_implies_attackerKnows
    . exact comp
    . exact sent

theorem compromisedProtocolRun_properties:
  let tr := (compromisedProtocolRun.run Trace.empty).snd.val
  let bytes := (compromisedProtocolRun.run Trace.empty).fst.get (by native_decide)
  tr.Reachable reachability ∧
  ∃ (tr1 tr2 : Nat),
    Communication.Confidential.confidentialMessageSentAt tr alice bob bytes tr1
    ∧ Communication.Confidential.participantCompromisedAt tr bob tr2
    ∧ bytes.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.PreservesReachability_to_Reachable compromisedProtocolRun_preservesReachability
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
      apply Communication.Confidential.confidentialMessageSentAt_participantCompromisedAt_implies_attackerKnows
      . assumption
      . assumption
    grind
    done

#print axioms compromisedProtocolRun_properties

end compromised


















section compromised_after_send

def compromised_after_sendProtocolRun : Traceful Bytes := do
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let msg' ← Communication.Confidential.receiveConfidential alice bob j
  let _ ← Communication.Confidential.compromiseParticipant bob
  let _ ← receive_message alice bob j
  return msg'

def compromised_after_send_trace := (compromised_after_sendProtocolRun.run Trace.empty).snd.val
#eval compromised_after_send_trace

#guard (compromised_after_sendProtocolRun.run Trace.empty).fst.isSome

theorem compromised_after_sendProtocolRun_preservesReachability
  : compromised_after_sendProtocolRun.PreservesReachability reachability (fun _ => True) (fun m tr => m.AttackerKnows tr)
:= by
  unfold compromised_after_sendProtocolRun
  intro tr tr_inv _

  -- prepare_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply prepare_message.preservesReachability _ alice bob
  . assumption
  . assumption
  intro i tr post tr_inv le
  obtain ⟨msg', event⟩ := post

  -- send_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply send_message.preservesReachability _ alice bob msg' i msg'.payload
  . assumption
  . grind
  intro j tr post tr_inv le

  -- -- cannot use this as the last statement?
  -- receiveConfidential
  apply Traceful.PreservesReachabilityFrom_bind
  -- . apply Traceful.PreservesReachability_base Communication.Confidential.receiveConfidential.reachability _ (alice, bob, j)
  . apply Communication.Confidential.receiveConfidential.preservesReachability reachability alice bob j
  . assumption
  . grind
  intro msg_bytes tr post tr_inv le

  -- compromiseParticipant
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Communication.Confidential.compromiseParticipant.preservesReachability _ (bob)
  . assumption
  . assumption
  intro _ tr post tr_inv le

  -- receive_message
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base receive_message.reachability _ (alice, bob, j)
  . assumption
  . assumption
  intro k tr post tr_inv le

  apply Traceful.PreservesReachabilityFrom_pure
  . grind
  . have comp : Communication.Confidential.participantCompromised tr bob := by
      grind[Communication.Confidential.participantCompromised_le]
    have sent : Communication.Confidential.confidentialMessageSentAt tr alice bob msg_bytes j := by
      grind[Communication.Confidential.confidentialMessageSentAt_le]
    have sent : Communication.Confidential.confidentialMessageSent tr alice bob msg_bytes := by
      simp[Communication.Confidential.confidentialMessageSent]
      refine ⟨j, ?_⟩
      exact sent
    apply Communication.Confidential.confidentialMessageSent_participantCompromised_implies_attackerKnows
    . exact comp
    . exact sent

theorem compromised_after_sendProtocolRun_properties:
  let tr := (compromisedProtocolRun.run Trace.empty).snd.val
  let bytes := (compromisedProtocolRun.run Trace.empty).fst.get (by native_decide)
  tr.Reachable reachability ∧
  ∃ (tr1 tr2 : Nat),
    Communication.Confidential.confidentialMessageSentAt tr alice bob bytes tr1
    ∧ Communication.Confidential.participantCompromisedAt tr bob tr2
    ∧ bytes.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.PreservesReachability_to_Reachable compromisedProtocolRun_preservesReachability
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
      apply Communication.Confidential.confidentialMessageSentAt_participantCompromisedAt_implies_attackerKnows
      . assumption
      . assumption
    grind
    done

#print axioms compromisedProtocolRun_properties

end compromised_after_send






















section honest_from_attacker

def honest_from_attackerProtocolRun : Traceful Unit := do
  -- attacker prepares msg for bob
  -- let _msg ← prepare_message alice bob
  let j ← Communication.Confidential.sendConfidentialAttacker alice bob msg
  let _ ← receive_message alice bob j
  return ()

#guard (honest_from_attackerProtocolRun.run Trace.empty).fst = some ()

def honest_from_attacker_trace := (honest_from_attackerProtocolRun.run Trace.empty).snd.val
#eval honest_from_attacker_trace

theorem honest_from_attackerProtocolRun_preservesReachability
  : honest_from_attackerProtocolRun.PreservesReachability reachability (fun _ => True) (fun _ _ => True)
:= by
  unfold honest_from_attackerProtocolRun
  intro i tr tr_inv

  -- sendConfidentialAttacker
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base Communication.Confidential.sendConfidentialAttacker.reachability _ (alice, bob, msg)
  . assumption
  . unfold Communication.Confidential.sendConfidentialAttacker.reachability
    grind[Literal.attacker_knows_literalToBytes]
  intro j tr post tr_inv le

  -- receiveConfidential
  apply Traceful.PreservesReachabilityFrom_bind
  . apply Traceful.PreservesReachability_base receive_message.reachability _ (alice, bob, j)
  . assumption
  . unfold receive_message.reachability
    simp

  intro j tr post tr_inv le
  apply Traceful.PreservesReachabilityFrom_pure
  . grind
  . grind

theorem honest_from_attackerProtocolRun_properties
  [DecidableEq Bytes]
: let tr := (compromisedProtocolRun.run Trace.empty).snd.val
  tr.Reachable reachability ∧
  ∃ (tr1 : Nat),
  Communication.Confidential.confidentialMessageSentAt tr alice bob msg tr1
  ∧ msg.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.PreservesReachability_to_Reachable compromisedProtocolRun_preservesReachability
      grind
    refine ⟨ 0, ⟨ ?_, ?_ ⟩ ⟩
    . simp only[Communication.Confidential.confidentialMessageSentAt]
      let xentry : Communication.Confidential.ExecEntryT := {sender:=alice, receiver:=bob, payload:=msg}
      let entry : Option Communication.Confidential.ExecEntryT := tr.at? 0
      let entry : Option ExecEntryT := tr.at? 0
      have : entry.isSome := by native_decide
      have : (entry.get (by assumption)).id = 7 := by native_decide
      -- native_decide
      sorry
    . grind[Literal.attacker_knows_literalToBytes]

#print axioms honest_from_attackerProtocolRun_properties

end honest_from_attacker






end DY.Example.SingleConfMessage
