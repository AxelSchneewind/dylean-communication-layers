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

-- Label to represent compromising a single transfer nonce
def NonceCompromiseLabel
  (participant : Participant) (confidentiality_nonce : Nat) : Label := {
  IsCorrupt tr := singleMessageConfidentialityCompromised tr participant confidentiality_nonce
  isCorrupt_mono tr1 tr2 := by grind[grind_mono]
}

-- Label to represent compromising a participants communication.
-- If this label is corrupt, all messages sent to this participant
-- can be read.
def ParticipantCompromiseLabel
  (participant : Participant) : Label := {
  IsCorrupt tr := participantConfidentialityCompromised tr participant
  isCorrupt_mono tr1 tr2 := by grind[grind_mono]
}

-- Label to represent any compromise of a specific transfer
def CommunicationLabelInflight
  (sender receiver : Participant) (bytes: Bytes) (confidentiality_nonce : Nat) : Label := {
  IsCorrupt tr :=
    True ∧
    -- BETTER:
    -- authenticatedConfidentialMessageSentWith tr sender receiver bytes {confidentiality_nonce, from_attacker:=false} ∧
    (participantConfidentialityCompromised tr receiver ∨ singleMessageConfidentialityCompromised tr receiver confidentiality_nonce)
  isCorrupt_mono tr1 tr2 := by grind[grind_mono]
}

def CommunicationLabel
  (sender receiver : Participant) (bytes: Bytes) : Label := {
  IsCorrupt tr := ∃ nonce, (CommunicationLabelInflight sender receiver bytes nonce).IsCorrupt tr
  isCorrupt_mono tr1 tr2 := by grind[grind_mono]
}

theorem CommunicationLabel_canflow_CommunicationLabelInflight
  (sender receiver : Participant) (bytes : Bytes) (nonce : Nat) (tr : ExecTrace) :
  (CommunicationLabel sender receiver bytes).CanFlow (CommunicationLabelInflight sender receiver bytes nonce) tr
  := by
    unfold Label.CanFlow
    intro trLater h_le comp
    simp[CommunicationLabel]
    exists nonce

-- @[grind .]
-- theorem isCorrupt_CommunicationLabel
--   (participant: Participant)
--   (tr: ExecTrace)
--   : (CommunicationLabel participant).IsCorrupt tr = ∃ msg_handle, messageConfidentialityCompromised tr participant msg_handle
-- := by
--   simp [CommunicationLabel]
--   done
--
@[grind .]
theorem CommunicationLabelInflight_isCorrupt_from_participantCompromise
  (sender receiver : Participant) (bytes : Bytes) (confidentiality_nonce : Nat) (tr : ExecTrace) :
  authenticatedConfidentialMessageSentWith tr sender receiver bytes {confidentiality_nonce, from_attacker:=false} →
  participantConfidentialityCompromised tr receiver →
  (CommunicationLabelInflight sender receiver bytes confidentiality_nonce).IsCorrupt tr
:= by
  simp [CommunicationLabelInflight]
  grind

@[grind .]
theorem CommunicationLabelInflight_isCorrupt_from_nonceCompromise
  (sender receiver : Participant) (bytes : Bytes) (confidentiality_nonce : Nat) (tr : ExecTrace) :
  authenticatedConfidentialMessageSentWith tr sender receiver bytes {confidentiality_nonce, from_attacker:=false} →
  singleMessageConfidentialityCompromised tr receiver confidentiality_nonce →
  (CommunicationLabelInflight sender receiver bytes confidentiality_nonce).IsCorrupt tr
:= by
  simp [CommunicationLabelInflight]
  grind

end labels
