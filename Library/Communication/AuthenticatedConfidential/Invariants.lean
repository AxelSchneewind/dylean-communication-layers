module

public import DY.Bytes.Basic
public import DY.Trace.Basic
public import DY.Label
public import DY.Actions.PersistentLocalState

public import DyleanExtensions.Trace.Invariant

public import Library.Communication.AuthenticatedConfidential.Core
import all Library.Communication.AuthenticatedConfidential.Core

public import Library.Communication.AuthenticatedConfidential.Labels

namespace DY.Communication.AuthenticatedConfidential

variable [Bytes.Def]


public
class CommunicationInvariants [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] where
  -- holds as long as authentication is not compromised
  authenticated : ProofTrace → Participant → Participant → Bytes → Prop

  authenticated_mono : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → authenticated tr1 sender receiver payload →
    authenticated tr2 sender receiver payload

  -- holds as long as confidentiality is not compromised
  confidential : ProofTrace → Participant → Participant → Bytes → Prop

  confidential_mono : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → confidential tr1 sender receiver payload →
    confidential tr2 sender receiver payload

grind_pattern [grind_mono] CommunicationInvariants.authenticated_mono =>
tr1 ≤ tr2, CommunicationInvariants.authenticated tr1 sender receiver payload

grind_pattern [grind_mono] CommunicationInvariants.confidential_mono =>
tr1 ≤ tr2, CommunicationInvariants.confidential tr1 sender receiver payload


public section invariants
variable
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]

-- entry invariant
instance
  : Trace.Invariant.Part TracePart.Proof
where
  Invariant tr entry :=
    -- sent by attacker or :
    ( ¬ entry.from_attacker ∧
      (
        CommunicationInvariants.authenticated tr entry.sender entry.receiver entry.payload
      ∧ CommunicationInvariants.confidential tr entry.sender entry.receiver entry.payload
      ∧ (entry.payload.KnowableBy (ConfidentialPreparedCommunicationLabel entry.receiver) tr)
      )
    )
    ∨ ( entry.from_attacker ∧
      participantAuthenticationCompromised tr.erase entry.sender ∧
      entry.payload.Publishable tr
    )
    -- -- sent by attacker or :
    -- (entry.from_attacker ∨
    --   CommunicationInvariants.authenticated tr entry.sender entry.receiver entry.payload)
    -- ∧ (
    --   -- label corrupt
    --   entry.payload.Publishable tr ∨
    --   (entry.payload.KnowableBy (ConfidentialCommunicationLabel entry.receiver tr.length) tr ∧ (CommunicationInvariants.confidential tr entry.sender entry.receiver entry.payload)))
    -- ∧ (¬ entry.from_attacker ∨
    --   participantAuthenticationCompromised tr.erase entry.sender
    -- )

theorem FromAttacker_or_Authenticated_from_Invariant (tr: ProofTrace) (entry : TracePart.Proof)
  (h_inv : Trace.Invariant.Part.Invariant tr entry) :
  (entry.from_attacker ∨ CommunicationInvariants.authenticated tr entry.sender entry.receiver entry.payload)
  := by simp[Trace.Invariant.Part.Invariant] at h_inv; grind

theorem FromAttacker_implies_ParticipantAuthenticationCompromised_from_Invariant (tr: ProofTrace) (entry : TracePart.Proof)
  (h_inv : Trace.Invariant.Part.Invariant tr entry) :
  (entry.from_attacker → participantAuthenticationCompromised tr.erase entry.sender)
  := by simp[Trace.Invariant.Part.Invariant] at h_inv; grind

omit
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]

public
instance
  : Trace.Invariant.Part Compromise.TracePart.Proof
where
  Invariant _tr _entry := True


end invariants









public section theorems


public
theorem entryInv_of_MessageSentAt
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has TracePart.Proof]
  [ExecTrace.Has Compromise.TracePart.Exec]
  [Trace.Invariant.Part TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  (sender receiver: Participant) (payload : Bytes)
  (i: Nat)
  (tr: ProofTrace)
  (h_inv: tr.Invariant)
  (h_sent: authenticatedConfidentialMessageSentAt tr.erase sender receiver payload i)
  :
  let entry := (((tr.at? i) : Option TracePart.Exec).get (by grind[Trace.at?_erase_eq_none]));
  Trace.Invariant.Part.Invariant (tr.prefix i) entry
:= by apply Trace.invariant_at? tr i (by grind); grind[authenticatedConfidentialMessageSentAt]

public
theorem entryInv_of_MessageSentByAttackerAt
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Part TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  (sender receiver: Participant) (payload : Bytes)
  (i: Nat)
  (tr: ProofTrace)
  (h_inv: tr.Invariant)
  (h_sent: authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver payload i)
  :
  let entry := (((tr.at? i) : Option TracePart.Exec).get (by grind[Trace.at?_erase_eq_none]));
  Trace.Invariant.Part.Invariant (tr.prefix i) entry
:= by apply Trace.invariant_at? tr i (by grind); grind[authenticatedConfidentialMessageSentAt]

namespace Compromise

omit [Bytes.Def]

public
theorem entryInv_of_participantConfidentialityCompromisedAt
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Part TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  (participant: Participant)
  (i: Nat)
  (tr: ProofTrace)
  (h_inv: tr.Invariant)
  (h_comp: participantConfidentialityCompromisedAt tr.erase participant i)
  :
  let entry := (((tr.at? i) : Option Compromise.TracePart.Exec).get (by grind[participantConfidentialityCompromisedAt, Trace.at?_erase_eq_none]));
  Trace.Invariant.Part.Invariant (tr.prefix i) entry
:= by apply Trace.invariant_at? tr i (by grind); grind[participantConfidentialityCompromisedAt]

end Compromise






theorem authenticationCompromised_from_SentByAttackerAt
  [ExecTrace.Def] [ExecTrace has% Compromise] [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def] [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Def] [Bytes.Invariants.Def] [CommunicationInvariants]
  [Trace.Invariant.Has TracePart.Proof]
  (sender receiver : Participant) (msg: Bytes) (msg_handle : Nat)
  (tr: ProofTrace) :
  Trace.Invariant tr →
  authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver msg msg_handle →
  participantAuthenticationCompromised (tr.erase.prefix msg_handle) sender
  := by
    intro tr_inv sent
    have := entryInv_of_MessageSentByAttackerAt sender receiver msg msg_handle tr (by grind) sent
    simp[Trace.Invariant.Part.Invariant] at this
    grind








end theorems
