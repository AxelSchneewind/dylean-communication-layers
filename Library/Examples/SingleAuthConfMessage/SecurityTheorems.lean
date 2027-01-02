module


import DY.Meta
import DY.Meta.Utils
import DY.Actions.PersistentLocalState
import all DyleanExtensions.Bytes.AttackerKnowledge
import all DY.Trace.Invariant
import all DY.Label.Labels
public import Library.Examples.SingleAuthConfMessage.Specification
public import Library.Examples.SingleAuthConfMessage.Proof
import all Library.Examples.SingleAuthConfMessage.Proof
public import Library.Examples.SingleAuthConfMessage.Instance

import all Library.Communication.AuthenticatedConfidential
import all Library.Communication.AuthenticatedConfidential.Proof

open DY.Communication.AuthenticatedConfidential

namespace DY.Example.SingleAuthConfMessage

public
theorem message_authentication
      (sender receiver:Participant)
      (msg:single_message) (receive_time : Nat)
    : ∀ (tr : ExecTrace),
    tr.Reachable transitionSystem →
    (
        tr.EventLoggedAt ({sender, receiver, msg} : single_message_receive_event) receive_time →
        ((tr.prefix receive_time).EventLogged ({sender, receiver, msg} : single_message_send_event) ∨
        Communication.AuthenticatedConfidential.participantAuthenticationCompromised tr sender)
    ) := by
      -- requires Trace.invariant_of_reachable.Part for Communication
      apply Trace.forall_reachable_of_forall_invariant
      intro tr h_trinv
      -- authentication
      intro h_recv_event
      have event_invariant := Trace.eventInv_of_eventLoggedAt _ receive_time _ h_trinv h_recv_event
      simp [ProtocolEvent.EventInv.Invariant] at event_invariant
      obtain ⟨ e1, log | comp ⟩ := event_invariant
      . left
        assumption
      . right
        apply participantAuthenticationCompromised.mono (tr.erase.prefix receive_time)
        . grind
        . assumption
      done

public
theorem confidentiality
      (sender receiver:Participant)
      (msg:single_message) (send_time : Nat)
    : ∀ (tr : ExecTrace),
    tr.Reachable transitionSystem →
    (
        tr.EventLoggedAt ({sender, receiver, msg} : single_message_send_event) send_time →
        msg.payload.AttackerKnows tr →
        (
          -- TODO: get stronger assertion: link nonce to message
          participantConfidentialityCompromised tr receiver
          ∨ (∃ nonce, singleMessageConfidentialityCompromised tr receiver nonce)
          ∨ (∃ s r, PersistentLocalState.LocalStateCompromised s ({receiver:=r, msg:=msg}: single_message_send_state) tr)
          ∨ (∃ r, PersistentLocalState.LocalStateCompromised r ({msg:=msg}: single_message_receive_state) tr)
        )
    ) := by
      -- requires Trace.invariant_of_reachable.Part for Communication
      apply Trace.forall_reachable_of_forall_invariant
      intro tr h_trinv
      -- confidentiality
      intro h_send_event h_attackerknows
      have send_event_inv := Trace.eventInv_of_eventLoggedAt _ send_time _ h_trinv h_send_event
      simp [ProtocolEvent.EventInv.Invariant] at send_event_inv
      simp_all[single_message_label]
      obtain ⟨ bytes_inv, send_event_inv ⟩ := send_event_inv
      have : (msg.payload.label (tr.prefix send_time)).IsCorrupt tr.erase := by grind
      rw[send_event_inv] at this
      simp[Label.isCorrupt_join] at this
      simp[CommunicationLabel, single_message_send_state_label, single_message_receive_state_label] at this
      obtain conf | send | recv := this
      . simp[Communication.AuthenticatedConfidential.CommunicationLabelInflight] at conf
        obtain ⟨ nonce, n | p ⟩ := conf
        . left; assumption
        . right; left; exists nonce
      -- . obtain ⟨handle, ⟨ payload, sender, receiver⟩, ⟨entry_at, recv_eq, comp ⟩ ⟩ := conf
      --   rename_i confidentiality_nonce
      --   cases comp
      --   . -- PROBLEM: need to prove that message was only sent once, and that this one entry was compromised
      --     left
      --     simp[messageConfidentialityCompromised]
      --     let entry := ({ payload, sender, receiver, confidentiality_nonce } : Communication.AuthenticatedConfidential.TracePart.Exec)
      --     exists entry
      --     constructor
      --     . grind
      --     . grind
      --     sorry
      --   . sorry
      . grind
      . grind
      done

public
theorem message_authentication_and_confidentiality
      (sender receiver:Participant)
      (msg:single_message) (receive_time send_time : Nat)
    : ∀ (tr : ExecTrace),
    tr.Reachable transitionSystem →
    (
        tr.EventLoggedAt ({sender, receiver, msg} : single_message_receive_event) receive_time →
        (tr.prefix receive_time).EventLogged ({sender, receiver, msg} : single_message_send_event) ∨
        Communication.AuthenticatedConfidential.participantAuthenticationCompromised tr sender
    ) ∧ (
        tr.EventLoggedAt ({sender, receiver, msg} : single_message_send_event) send_time →
        msg.payload.AttackerKnows tr →
        (
          -- TODO: get stronger assertion: msg_handle = send_time as message is only sent once
          participantConfidentialityCompromised tr receiver
          ∨ (∃ nonce, singleMessageConfidentialityCompromised tr receiver nonce)
          ∨ (∃ s r, PersistentLocalState.LocalStateCompromised s ({receiver:=r, msg:=msg}: single_message_send_state) tr)
          ∨ (∃ r, PersistentLocalState.LocalStateCompromised r ({msg:=msg}: single_message_receive_state) tr)
        )
    ) := by
      intro tr reach
      constructor
      . apply message_authentication
        assumption
      . apply confidentiality
        assumption

#print axioms message_authentication_and_confidentiality
