module

public import Library.Examples.SingleAuthConfMessage.Specification
public import Library.Examples.SingleAuthConfMessage.SecurityTheorems
import Library.Examples.SingleAuthConfMessage.Instance
public meta import Library.Examples.SingleAuthConfMessage.Instance

import all Library.Communication.AuthenticatedConfidential


import all DY.Actions.Network
import all DyleanExtensions.Actions.ProtocolEvent
import all DY.Bytes.AttackerKnowledge

-- for formatting
public meta import Library.Examples.SingleAuthConfMessage.Printing
public import Init.Data.Format.Basic
public meta import Library.Examples.SingleAuthConfMessage.ReachabilityTactic


namespace DY.Example.SingleAuthConfMessage

abbrev alice := "Alice"
abbrev bob := "Bob"
abbrev msg_string := "evil message"
abbrev msg : Bytes := Literal.literalToBytes msg_string.toByteArray

namespace honest

def ProtocolRun: Traceful Unit := do
  -- alice prepares msg for bob
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let _ ← receive_message alice bob j
  return ()

#guard (ProtocolRun.run Trace.empty).fst = some ()

def ProtocolRun_trace := (ProtocolRun.run Trace.empty).snd.val

theorem ProtocolRun_preservesReachability
  : ProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold ProtocolRun
  intro tr reach _

  reachability_step i prepare_message (alice, bob)
  reachability_step j send_message (alice, bob, i)
  reachability_step m receive_message (alice, bob, j)

  apply Traceful.PreservesReachabilityFrom.pure
  grind
  grind

theorem ProtocolRun_properties:
  let tr := (ProtocolRun.run Trace.empty).snd.val
  tr.Reachable transitionSystem ∧
  ∃ (tr1 tr2 : Nat) (msg : single_message),
  tr1 ≤ tr2
  ∧ tr.EventLoggedAt (single_message_send_event.mk alice bob msg) tr1
  ∧ tr.EventLoggedAt (single_message_receive_event.mk alice bob msg) tr2
  ∧ ¬ msg.payload.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability ProtocolRun_preservesReachability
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
    intro a
    sorry

#print axioms ProtocolRun_properties

end honest







namespace compromise_message_confidentiality

-- send -> compromise -> receive
def ProtocolRun : Traceful (Bytes × Bytes) := do
  -- before
  let i ← prepare_message alice bob
  let j ← send_message alice bob i

  -- compromise
  let c ← Communication.AuthenticatedConfidential.compromiseMessageConfidentiality bob 3
  let msg1 ← Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker alice bob j c
  let _ ← receive_message alice bob j

  -- after
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let msg2 ← Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker alice bob j c
  let _ ← receive_message alice bob j
  return ⟨ msg1, msg2 ⟩

def trace := (ProtocolRun.run Trace.empty).snd.val
#eval trace

#guard (ProtocolRun.run Trace.empty).fst.isSome

theorem ProtocolRun_preservesReachability
  : ProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold ProtocolRun
  intro tr tr_inv _

  reachability_step i prepare_message (alice, bob)
  reachability_step j send_message (alice, bob, i)
  reachability_step c Communication.AuthenticatedConfidential.compromiseMessageConfidentiality (bob, 3)
  reachability_step msg' Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker (alice, bob, j, c)
  reachability_step j receive_message (alice, bob, j)
  reachability_step i prepare_message (alice, bob)
  reachability_step j send_message (alice, bob, i)
  reachability_step c2 Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker (alice, bob, j, c)
  reachability_step j2 receive_message (alice, bob, j)

  apply Traceful.PreservesReachabilityFrom.pure
  . grind
  . trivial
  done

theorem ProtocolRun_properties:
  let res := (ProtocolRun.run Trace.empty)
  let tr := res.snd.val
  let ⟨msg1, msg2⟩ := res.fst.get (by native_decide)
  tr.Reachable transitionSystem ∧
  ∃ (tr1 tr2 tr3 nonce: Nat),
    Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt tr alice bob msg1 tr1
    ∧ Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt tr alice bob msg2 tr2
    ∧ Communication.AuthenticatedConfidential.messageConfidentialityCompromisedAt tr bob nonce tr3
    ∧ msg1.AttackerKnows tr
    ∧ ¬ msg2.AttackerKnows tr
  := by
    intro res
    let send_time_1 := 3
    let send_time_2 := 11
    let comp_time   := 4
    let nonce := 3
    refine ⟨ ?_, send_time_1, send_time_2, comp_time, nonce, ?_, ?_, ?_, ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability ProtocolRun_preservesReachability
      grind
    . simp[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
      exists send_time_1
      native_decide
    . simp[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
      exists 11
      native_decide
    . simp[Communication.AuthenticatedConfidential.messageConfidentialityCompromisedAt]
      sorry
    . -- bytes were put onto network
      apply Trace.attackerKnows_of_messageSentAt _ _ comp_time.succ
      simp[Trace.messageSentAt_iff_messageSentAt?_eq_some]
      native_decide
    . -- bytes were not compromised
      sorry
    done

#print axioms ProtocolRun_properties

end compromise_message_confidentiality








namespace compromise_participant_confidentiality

-- send -> compromise -> receive
def ProtocolRun : Traceful (Bytes × Bytes) := do
  -- before
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let c ← Communication.AuthenticatedConfidential.compromiseParticipantConfidentiality bob
  let msg1 ← Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker alice bob j c
  let _ ← receive_message alice bob j

  -- after
  let i ← prepare_message alice bob
  let j ← send_message alice bob i
  let msg2 ← Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker alice bob j c
  let _ ← receive_message alice bob j
  return ⟨ msg1, msg2 ⟩

def trace := (ProtocolRun.run Trace.empty).snd.val
#eval trace

#guard (ProtocolRun.run Trace.empty).fst.isSome

theorem ProtocolRun_preservesReachability
  : ProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold ProtocolRun
  intro tr tr_inv _

  reachability_step i prepare_message (alice, bob)
  reachability_step j send_message (alice, bob, i)
  reachability_step c Communication.AuthenticatedConfidential.compromiseParticipantConfidentiality (bob)
  reachability_step msg' Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker (alice, bob, j, c)
  reachability_step j receive_message (alice, bob, j)
  reachability_step i prepare_message (alice, bob)
  reachability_step j send_message (alice, bob, i)
  reachability_step c2 Communication.AuthenticatedConfidential.receiveAuthenticatedConfidentialAttacker (alice, bob, j, c)
  reachability_step j2 receive_message (alice, bob, j)

  apply Traceful.PreservesReachabilityFrom.pure
  . grind
  . trivial
  done

theorem ProtocolRun_properties:
  let res := (ProtocolRun.run Trace.empty)
  let tr := res.snd.val
  let ⟨msg1, msg2⟩ := res.fst.get (by native_decide)
  tr.Reachable transitionSystem ∧
  ∃ (tr1 tr2 tr3: Nat),
    Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt tr alice bob msg1 tr1
    ∧ Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt tr alice bob msg2 tr2
    ∧ Communication.AuthenticatedConfidential.participantConfidentialityCompromisedAt tr bob tr3
    ∧ msg1.AttackerKnows tr
    ∧ msg2.AttackerKnows tr
  := by
    intro res
    let send_time_1 := 3
    let send_time_2 := 11
    let comp_time   := 4
    refine ⟨ ?_, send_time_1, send_time_2, comp_time, ?_, ?_, ?_, ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability ProtocolRun_preservesReachability
      grind
    . simp[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
      exists send_time_1
      native_decide
    . simp[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
      exists 11
      native_decide
    . simp[Communication.AuthenticatedConfidential.participantConfidentialityCompromisedAt]
      native_decide
    . -- bytes were put onto network
      apply Trace.attackerKnows_of_messageSentAt _ _ comp_time.succ
      simp[Trace.messageSentAt_iff_messageSentAt?_eq_some]
      native_decide
    . -- bytes were sent after compromise event
      apply Communication.AuthenticatedConfidential.attackerKnows_of_compromised_then_MessageSentAt res.snd.val alice bob _ send_time_2 comp_time _
      . simp[Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt]
        exists 11
        native_decide
      . simp[Communication.AuthenticatedConfidential.messageConfidentialityCompromisedAt]
        cases h:res.fst
        . -- run failed: would impliy reachability is false
          sorry
        let ⟨msg1, msg2⟩ := res.fst.get (by grind)
        let entry : Communication.AuthenticatedConfidential.TracePart.Exec := { sender:=alice, receiver:=bob, payload:=msg2, info:={confidentiality_nonce:=11, from_attacker:=false} }
        exists entry
        refine ⟨?_,?_,?_⟩
        . -- native_decide
          sorry
        . grind
        . left
          simp[Communication.AuthenticatedConfidential.participantConfidentialityCompromisedAt]
          native_decide

    done

#print axioms ProtocolRun_properties

end compromise_participant_confidentiality




















































namespace compromised_from_attacker

def ProtocolRun : Traceful Unit := do
  let c ← Communication.AuthenticatedConfidential.compromiseParticipantAuthentication alice
  let j ← Communication.AuthenticatedConfidential.sendAuthenticatedConfidentialAttacker alice bob msg c
  let _ ← receive_message alice bob j
  return ()

#guard (ProtocolRun.run Trace.empty).fst = some ()

def _trace := (ProtocolRun.run Trace.empty).snd.val
#eval (traceToStr _trace)

theorem ProtocolRun_preservesReachability
  : ProtocolRun.PreservesReachability transitionSystem (fun _ => True) (fun _ _ => True)
:= by
  unfold ProtocolRun
  intro i tr tr_inv

  reachability_step c Communication.AuthenticatedConfidential.compromiseParticipantAuthentication (alice)
  rename_i tr _ _ _

  -- sendAuthenticatedConfidentialAttacker
  apply Traceful.PreservesReachabilityFrom.bind
  . apply TransitionSystem.preservesReachability_step Communication.AuthenticatedConfidential.sendAuthenticatedConfidentialAttacker.transitionSystem _ (alice,bob,msg,c)
  . assumption
  . have := Literal.attackerKnows_literalToBytes "evil message".toByteArray tr
    exact this
  intro j tr post tr_inv le

  reachability_step j receive_message (alice, bob, j)

  apply Traceful.PreservesReachabilityFrom.pure
  . grind
  . grind
  done

theorem ProtocolRun_properties:
  let tr := (ProtocolRun.run Trace.empty).snd.val
  tr.Reachable transitionSystem ∧
  (∃ (tr1 : Nat), Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentByAttackerAt tr alice bob msg tr1) ∧
  (∃ (tr2 : Nat), tr.EventLoggedAt ({sender:=alice, receiver:=bob, msg:={payload:=msg}} : single_message_receive_event) tr2)
  ∧ msg.AttackerKnows tr
  := by
    intro tr
    refine ⟨ ?_, ?_ ⟩
    . apply Traceful.reachable_of_preservesReachability ProtocolRun_preservesReachability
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

#print axioms ProtocolRun_properties

end compromised_from_attacker






end DY.Example.SingleAuthConfMessage
