module


import DY.Meta
import DY.Meta.Utils
import DY.Actions.PersistentLocalState
import all DY.Bytes.AttackerKnowledge
import all DY.Trace.Invariant
import all DY.Label.Labels
public import Library.Examples.SingleAuthConfMessage.Specification
public import Library.Examples.SingleAuthConfMessage.Proof
import all Library.Examples.SingleAuthConfMessage.Proof
public import Library.Examples.SingleAuthConfMessage.Instance

import all Library.Communication.AuthenticatedConfidential

namespace DY.Example.SingleAuthConfMessage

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
          Communication.AuthenticatedConfidential.participantConfidentialityCompromised tr receiver
          ∨ ∃ s r, PersistentLocalState.LocalStateCompromised s ({receiver:=r, msg:=msg}: single_message_send_state) tr
          ∨ ∃ r, PersistentLocalState.LocalStateCompromised r ({msg:=msg}: single_message_receive_state) tr
        )
    ) := by
      -- requires Trace.invariant_of_reachable.Part for Communication
      apply Trace.apply_Reachable_implies_Invariant
      intro tr h_trinv
      constructor
      . -- authentication
        intro h_recv_event
        have event_invariant := Trace.EventLoggedAt_imp_EventInv _ receive_time _ h_trinv h_recv_event
        simp [ProtocolEvent.EventInv.Invariant] at event_invariant
        obtain ⟨ e1, log | comp ⟩ := event_invariant
        . left
          assumption
        . right
          apply Communication.AuthenticatedConfidential.participantAuthenticationCompromised.mono (tr.erase.prefix receive_time)
          . grind
          . assumption
      . -- confidentiality
        intro h_send_event h_attackerknows
        have send_event_inv := Trace.EventLoggedAt_imp_EventInv _ send_time _ h_trinv h_send_event
        simp [ProtocolEvent.EventInv.Invariant] at send_event_inv
        simp_all[single_message_label]
        obtain ⟨ bytes_inv, send_event_inv ⟩ := send_event_inv
        have : (msg.payload.label (tr.prefix send_time)).IsCorrupt tr.erase := by grind
        rw[send_event_inv] at this
        simp[Label.joinIsCorrupt] at this
        simp[Communication.AuthenticatedConfidential.ConfidentialCommunicationLabel, single_message_send_state_label, single_message_receive_state_label] at this
        obtain conf | send | recv := this
        . grind
        . grind
        . grind
      done
