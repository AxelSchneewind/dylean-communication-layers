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

-- For authenticated messages we can prove on the receiver side that either the
-- sender triggered a send event or the sender is corrupt.
public
theorem sender_authentication
      (sender receiver:Participant)
      (msg:single_message) (time : Nat)
    : ∀ tr: ExecTrace,
    tr.Reachable reachability →
    tr.EventLoggedAt ({sender, receiver, msg} : single_message_receive_event)  time →
    (
      (tr.prefix time).EventLogged ({sender, msg} : single_message_send_event)
      ∨ Communication.Authenticated.participantCompromised (tr.prefix time) sender
    ) := by
      -- requires ReachableImpliesInvariant for Communication
      apply Trace.apply_Reachable_implies_Invariant
      intro tr h_trinv h_recv_event
      have event_invariant : single_message_receive_event.Invariant.invariant (tr.prefix time) (single_message_receive_event.mk sender receiver msg) := by
        -- receive event logged
        have recv_event_inv := Trace.EventLoggedAt_imp_EventInv _ time _ h_trinv h_recv_event
        simp [ProtocolEvent.EventInv.invariant] at recv_event_inv
        simp [ProtocolEvent.EventInv.invariant]
        grind[Communication.Authenticated.participantCompromised_le]
      simp [ProtocolEvent.EventInv.invariant, Trace.EventLogged] at event_invariant
      grind

-- For confidential messages we can prove on the receiver side that either the
-- sender triggered a send event or the sender is corrupt.
public
theorem message_confidentiality
      (sender receiver:Participant)
      (msg:single_message) (send_time : Nat)
    : ∀ tr: ExecTrace,
    tr.Reachable reachability →
    tr.EventLoggedAt ({sender, receiver, msg} : single_message_send_event) send_time →
    msg.payload.AttackerKnows tr →
    ( -- attacker can only learn message by compromising receiver communication keys or participant states
      Communication.Confidential.participantCompromised tr receiver
      ∨ ∃ s r, PersistentLocalState.LocalStateCompromised s ({receiver:=r, msg:=msg}: single_message_send_state) tr
      ∨ ∃ r, PersistentLocalState.LocalStateCompromised r ({msg:=msg}: single_message_receive_state) tr
    ) := by
      -- requires ReachableImpliesInvariant for Communication
      apply Trace.apply_Reachable_implies_Invariant
      intro tr h_trinv h_send_event h_known
      have send_event_inv := Trace.EventLoggedAt_imp_EventInv _ send_time _ h_trinv h_send_event
      simp [ProtocolEvent.EventInv.invariant] at send_event_inv
      simp_all[single_message_label]--, single_message_state_label, Communication.Confidential.CommunicationLabel]
      obtain ⟨ bytes_inv, send_event_inv ⟩ := send_event_inv
      have : (msg.payload.label (tr.prefix send_time)).isCorrupt tr.erase := by grind
      rw[send_event_inv] at this
      simp[Label.joinIsCorrupt] at this
      grind[Communication.Confidential.CommunicationLabel, single_message_send_state_label, single_message_receive_state_label]




-- For authenticatedAuthenticatedConfidential messages we can prove on the receiver side that either the
-- sender triggered a send event or the sender is corrupt.
public
theorem message_authentication_confidentiality
      (sender receiver:Participant)
      (msg:single_message) (send_time : Nat)
    : sender_authentication sender receiver msg send_time ∧ message_confidentiality sender receiver msg send_time := by
      -- requires ReachableImpliesInvariant for Communication
      apply Trace.apply_Reachable_implies_Invariant
      intro tr h_trinv h_send_event h_known
      have send_event_inv := Trace.EventLoggedAt_imp_EventInv _ send_time _ h_trinv h_send_event
      simp [ProtocolEvent.EventInv.invariant] at send_event_inv
      simp_all[single_message_label]--, single_message_state_label, Communication.AuthenticatedConfidential.CommunicationLabel]
      obtain ⟨ bytes_inv, send_event_inv ⟩ := send_event_inv
      have : (msg.payload.label (tr.prefix send_time)).isCorrupt tr.erase := by grind
      rw[send_event_inv] at this
      simp[Label.joinIsCorrupt] at this
      grind[Communication.AuthenticatedConfidential.CommunicationLabel, single_message_send_state_label, single_message_receive_state_label]
