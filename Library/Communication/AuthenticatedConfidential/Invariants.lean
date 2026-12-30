module

public import DY.Bytes.Basic
public import DY.Trace.Basic
public import DY.Label
public import DY.Actions.PersistentLocalState

public import Library.Communication.AuthenticatedConfidential.Core
import all Library.Communication.AuthenticatedConfidential.Core

public import Library.Communication.AuthenticatedConfidential.Labels

namespace DY.Communication.AuthenticatedConfidential

variable [Bytes.Def]


public
class CommunicationInvariants [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] where
  authenticatedConfidential : ProofTrace → Participant → Participant → Bytes → Prop

  authenticatedConfidential_mono : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → authenticatedConfidential tr1 sender receiver payload →
    authenticatedConfidential tr2 sender receiver payload

grind_pattern [grind_mono] CommunicationInvariants.authenticatedConfidential_mono =>
tr1 ≤ tr2, CommunicationInvariants.authenticatedConfidential tr1 sender receiver payload

public section invariants

-- entry invariant
instance
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]
  : Trace.Invariant.Part TracePart.Proof
where
  Invariant tr entry :=
      entry.payload.Publishable tr
    ∨ (entry.payload.KnowableBy (ConfidentialCommunicationLabel entry.receiver tr.length) tr
      ∧ (CommunicationInvariants.authenticatedConfidential tr entry.sender entry.receiver entry.payload))


public
instance
  [ExecTrace.Def] [ProofTrace.Def]
  : Trace.Invariant.Part Compromise.TracePart.Proof
where
  Invariant _tr _entry := True


end invariants
