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

theorem authenticationCompromised_from_SentByAttacker
  [Trace.Invariant.Def]
  [ProofTrace.Has TracePart.Proof]
  (tr: ProofTrace) (entry : TracePart.Proof)
  (h_inv : Trace.Invariant tr)
  (h_le: handle < tr.length)
  (h: authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver msg handle):
  participantAuthenticationCompromised (tr.erase.prefix handle) sender
  := by
    simp[authenticatedConfidentialMessageSentByAttackerAt] at h
    obtain ⟨confidentiality_nonce, h⟩ := h
    let entry : TracePart.Exec := (tr.erase.at? handle).get (by grind)
    let pentry : TracePart.Proof := (tr.at? handle).get (by grind[Trace.at?_erase_eq_none])

    -- TODO: check if at?_erase_eq_some can be used in other places too
    have erase : ProofTrace.Part.erase pentry = entry := by grind[Trace.at?_erase_eq_some]
    simp[ProofTrace.Part.erase] at erase

    -- entry invariant
    have invariant_at := Trace.invariant_at tr handle (by grind) (by grind)
    have : Trace.Invariant.Part.Invariant (tr.prefix handle) pentry := by
      apply Trace.invariant_at? tr handle h_inv (by grind)
    simp[Trace.Invariant.Part.Invariant] at this
    grind


public
instance
  [ExecTrace.Def] [ProofTrace.Def]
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
  [ProofTrace.Has Compromise.TracePart.Proof]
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

namespace Compromise

omit [Bytes.Def]

public
theorem entryInv_of_participantConfidentialityCompromisedAt
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has TracePart.Proof]
  [ExecTrace.Has Compromise.TracePart.Exec]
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

end theorems
