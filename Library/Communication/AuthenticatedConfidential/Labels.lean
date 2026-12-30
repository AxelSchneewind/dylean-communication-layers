module

public import DY.Bytes.Basic
public import DY.Trace.Basic
public import DY.Label
public import DY.Actions.PersistentLocalState

public import Library.Communication.AuthenticatedConfidential.Core
import all Library.Communication.AuthenticatedConfidential.Core

namespace DY.Communication.AuthenticatedConfidential

variable [Bytes.Def]


public section labels
variable [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ExecTrace has% Compromise]

-- Label to represent compromising a participants communication.
-- If this label is corrupt, all messages sent to this participant
-- can be read.
def ConfidentialCommunicationLabel
  (participant : Participant) (msg_handle : Nat) : Label := {
  IsCorrupt tr := messageConfidentialityCompromised tr participant msg_handle
  isCorrupt_mono tr1 tr2 := messageConfidentialityCompromised.mono tr1 tr2 participant msg_handle
}

def ConfidentialPreparedCommunicationLabel
  (participant : Participant) : Label := {
  IsCorrupt tr := ∃ msg_handle, (∃ sender bytes, authenticatedConfidentialMessageSentAt tr sender participant bytes msg_handle) ∧ messageConfidentialityCompromised tr participant msg_handle
  isCorrupt_mono tr1 tr2 := by
    intro h_le h_pre
    have ⟨handle, ⟨ sender, bytes, sent⟩, h_pre ⟩ := h_pre
    refine ⟨handle, ⟨ sender, bytes, ?_ ⟩ , ?_⟩
    . grind
    . grind[messageConfidentialityCompromised.mono]
}

theorem ConfidentialPreparedCommunicationLabel_canflow_ConfidentialCommunicationLabel
  (receiver : Participant) (msg_handle : Nat) (tr : ExecTrace) :
  (ConfidentialPreparedCommunicationLabel receiver).CanFlow (ConfidentialCommunicationLabel receiver msg_handle) tr
  := by
    simp[Label.CanFlow, ConfidentialPreparedCommunicationLabel, ConfidentialCommunicationLabel]
    intro trLater h_le comp
    refine ⟨msg_handle, ?_ ⟩
    simp[messageConfidentialityCompromised, authenticatedConfidentialMessageSentAt]
    let ⟨entry, ⟨ entry_at, receiver_eq, comp ⟩ ⟩ := comp
    constructor
    . refine ⟨entry.sender, entry.payload, ?_⟩
      rw[← receiver_eq]
      assumption
    . grind[messageConfidentialityCompromised]

end labels
