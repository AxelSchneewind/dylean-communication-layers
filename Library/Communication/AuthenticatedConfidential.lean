module

public import DY.Trace
public import DY.Bytes
public import DY.Label.Basic
public import DY.Actions.PersistentLocalState
import DY.Meta.Step

import all DY.Trace.Invariant

public import DyleanExtensions
public import DyleanExtensions.Trace.Reachability

import all DY.Trace.Manipulation

namespace DY.Communication.AuthenticatedConfidential

variable [BytesFunctor]

section Execution

namespace Compromise

public
inductive Event where
  | Confidentiality (participant: Participant)
  | Authentication (participant: Participant)
  -- cases for individual messages (see PersistentLocalState)
  -- compromise events for forward-secrecy/missing forward-secrecy
  deriving DecidableEq


public
def Event.participant (e : Event) := match e with
    | Event.Confidentiality participant => participant
    | Event.Authentication participant => participant

public
abbrev ExecEntryT := Event

public
instance : Repr ExecEntryT where
  reprPrec e _ := match e with
        | Event.Confidentiality participant =>
          "compromised authentication of " ++ participant
        | Event.Authentication participant =>
          "compromised confidentiality of " ++ participant


end Compromise

section compromise

variable [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]

public
def compromiseParticipantAuthentication
  (participant : Participant): Traceful Nat := do
  appendEntry (Compromise.Event.Authentication participant)

@[expose]
public
def participantAuthenticationCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.at? i = some (Compromise.Event.Authentication participant)

@[expose]
public
def participantAuthenticationCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantAuthenticationCompromisedAt tr participant i

public
def compromiseParticipantConfidentiality
  (participant : Participant): Traceful Nat := do
  appendEntry (Compromise.Event.Confidentiality participant)

@[expose]
public
def participantConfidentialityCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.at? i = some (Compromise.Event.Confidentiality participant)

@[expose]
public
def participantConfidentialityCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantConfidentialityCompromisedAt tr participant i

end compromise


public
structure ExecEntryT where
  payload : Bytes
  sender : Participant
  receiver : Participant
  deriving DecidableEq

public
instance [Repr Bytes] : Repr ExecEntryT where
  reprPrec e _ := "communication: " ++ (repr e.payload) ++ " (" ++ e.sender ++ " → " ++ e.receiver ++ ")"


variable [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT]

public
def sendAuthenticatedConfidential (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: ExecEntryT)
  appendEntry entry

public
def receiveAuthenticatedConfidential (sender receiver : Participant) (handle: Nat): Traceful Bytes := do
  let entry: ExecEntryT ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload


-- Attacker functions
public
def sendAuthenticatedConfidentialAttacker [ExecTraceTypes.Has Compromise.ExecEntryT]
  (sender receiver : Participant) (msg: Bytes) (comp_handle: Nat): Traceful Nat := do
  let comp_entry: Compromise.ExecEntryT ← getEntryExtended comp_handle
  guard (comp_entry.participant = sender)
  let entry := ({sender, receiver, payload:=msg}: ExecEntryT)
  appendEntry entry

public
def receiveAuthenticatedConfidentialAttacker [ExecTraceTypes.Has Compromise.ExecEntryT]
  (sender receiver : Participant) (handle comp_handle: Nat): Traceful Bytes := do
  let comp_entry: Compromise.ExecEntryT ← getEntryExtended comp_handle
  guard (comp_entry.participant = receiver)
  let entry: ExecEntryT ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload


-- definitions like MessageSentAt from Network.lean
@[expose, grind]
public
def authenticatedConfidentialMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat) :=
  tr.at? i = some (ExecEntryT.mk bytes sender receiver)

@[expose, simp, grind]
public
def authenticatedConfidentialMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  exists i, authenticatedConfidentialMessageSentAt tr sender receiver bytes i

public
theorem authenticatedConfidentialMessageSentAt_le (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i
    → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
  := by
    unfold authenticatedConfidentialMessageSentAt
    grind[Trace.at?_le]

grind_pattern [grind_later] authenticatedConfidentialMessageSentAt_le =>
tr1 ≤ tr2, authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i

public
theorem authenticatedConfidentialMessageSentAt_le' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → authenticatedConfidentialMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length
    → authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i
  := by
      unfold authenticatedConfidentialMessageSentAt
      grind[Trace.at?_eq_some]

grind_pattern [grind_later] authenticatedConfidentialMessageSentAt_le' =>
tr1 ≤ tr2, i < tr1.length, authenticatedConfidentialMessageSentAt tr1 sender receiver bytes i

public
theorem authenticatedConfidentialMessageSent_le (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2
    → authenticatedConfidentialMessageSent tr1 sender receiver bytes
    → authenticatedConfidentialMessageSent tr2 sender receiver bytes
  := by
    unfold authenticatedConfidentialMessageSent
    have := authenticatedConfidentialMessageSentAt_le tr1 tr2 sender receiver bytes
    grind[authenticatedConfidentialMessageSentAt_le]

grind_pattern [grind_later] authenticatedConfidentialMessageSent_le =>
tr1 ≤ tr2, authenticatedConfidentialMessageSent tr1 sender receiver bytes

variable [ExecTraceTypes.Has Compromise.ExecEntryT]
omit [BytesFunctor]


public
theorem participantAuthenticationCompromisedAt_le
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantAuthenticationCompromisedAt tr1 participant i → participantAuthenticationCompromisedAt tr2 participant i
  := by
    unfold participantAuthenticationCompromisedAt
    grind

grind_pattern [grind_later] participantAuthenticationCompromisedAt_le =>
tr1 ≤ tr2, participantAuthenticationCompromisedAt tr1 participant i

public
theorem participantAuthenticationCompromised_le
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantAuthenticationCompromised tr1 participant → participantAuthenticationCompromised tr2 participant
    := by
      unfold participantAuthenticationCompromised
      unfold participantAuthenticationCompromisedAt
      grind

grind_pattern [grind_later] participantAuthenticationCompromised_le =>
tr1 ≤ tr2, participantAuthenticationCompromised tr1 participant

public
theorem participantConfidentialityCompromisedAt_le
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantConfidentialityCompromisedAt tr1 participant i → participantConfidentialityCompromisedAt tr2 participant i
  := by
    unfold participantConfidentialityCompromisedAt
    grind

grind_pattern [grind_later] participantConfidentialityCompromisedAt_le =>
tr1 ≤ tr2, participantConfidentialityCompromisedAt tr1 participant i

public
theorem participantConfidentialityCompromised_le
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantConfidentialityCompromised tr1 participant → participantConfidentialityCompromised tr2 participant
    := by
      unfold participantConfidentialityCompromised
      unfold participantConfidentialityCompromisedAt
      grind

grind_pattern [grind_later] participantConfidentialityCompromised_le =>
tr1 ≤ tr2, participantConfidentialityCompromised tr1 participant





-- Differs from authenticated
public
def baseAttackerKnowledge [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]: SubBaseAttackerKnowledge ExecEntryT where
  attackerKnows tr entry msg := entry.payload = msg ∧ (participantConfidentialityCompromised tr entry.receiver)

public
def Compromise.baseAttackerKnowledge [ExecTraceTypes] [ExecTraceTypes.Has AuthenticatedConfidential.ExecEntryT] [ExecTraceTypes.Has Compromise.ExecEntryT]: SubBaseAttackerKnowledge ExecEntryT where
  attackerKnows tr entry msg := -- ∃ sender, authenticatedConfidentialMessageSent tr sender entry.participant msg
          match entry with
            | .Confidentiality participant => ∃ sender, authenticatedConfidentialMessageSent tr sender participant msg
            | _ => False





-- QUESTION: show that im(TraceEntryHas.inj (EntryT:=EntryT)) are disjoint for different EntryT
-- @[grind .]
public
theorem TraceEntryHas.inj_injective_types
  [BytesFunctor]
  [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT] [ExecTraceTypes.Has Compromise.ExecEntryT]
  : ∀ ⦃ a₁ a₂ ⦄, (TraceEntryHas.inj (EntryT := ExecEntryT) (α := ExecTrace.Entry)) a₁
                ≠ (TraceEntryHas.inj (EntryT := Compromise.ExecEntryT) (α := ExecTrace.Entry)) a₂
:= by
  intro x1 x2
  have := TraceEntryHas.inj_proj_eq (EntryT := ExecEntryT) (α := ExecTrace.Entry) (TraceEntryHas.inj x1) x1
  have := TraceEntryHas.inj_proj_eq (EntryT := Compromise.ExecEntryT) (α := ExecTrace.Entry) (TraceEntryHas.inj x2) x2
  unfold TraceEntryHas.inj
  -- Here, we dont know that TraceEntryHas was defined through the combine macro.
  sorry




section

@[grind .]
public
theorem authenticatedConfidentialMessageSentAt_participantCompromisedAt_implies_attackerKnows
    [BytesFunctor]
    [ExecTraceTypes]
    [ExecTraceTypes.Has ExecEntryT]
    [ExecTraceTypes.Has Compromise.ExecEntryT]
    [BaseAttackerKnowledge] [AttackerKnowledge]
    [BaseAttackerKnowledge.Has baseAttackerKnowledge]
    [BaseAttackerKnowledge.Has Compromise.baseAttackerKnowledge]
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (send_time comp_time : Nat)
  : participantConfidentialityCompromisedAt tr receiver comp_time
    → authenticatedConfidentialMessageSentAt tr sender receiver bytes send_time
    → bytes.AttackerKnows tr
  := by
    intro comp sent
    simp[authenticatedConfidentialMessageSentAt] at sent
    simp[participantConfidentialityCompromisedAt] at comp
    have : send_time ≠ comp_time := by
      -- different types of entries => indices differ
      simp[Trace.at?, TraceEntryHas.inj_proj_eq] at comp sent
      obtain ⟨hc, comp⟩ := comp
      obtain ⟨hs, sent⟩ := sent
      have : tr.at comp_time hc ≠ tr.at send_time hs := by
        rw[sent, comp]
        -- QUESTION: show that im(TraceEntryHas.inj (EntryT:=EntryT)) are disjoint for different EntryT
        grind[TraceEntryHas.inj_injective_types]
      grind
    apply Bytes.AttackerKnows.prove_from_base
    by_cases (send_time = comp_time)
    . /- cannot use prove_BaseAttackerKnows because it would require one of the entry
         types on (tr.prefix ..._time). This case cannot even happen -/
      contradiction
    by_cases (send_time < comp_time)
    . -- message before compromise
      apply Trace.prove_BaseAttackerKnows Compromise.baseAttackerKnowledge tr
      . exact comp
      . simp[Compromise.baseAttackerKnowledge, authenticatedConfidentialMessageSentAt]
        refine ⟨sender, send_time, ?_⟩
        have : tr.prefix send_time ≤ tr.prefix comp_time := by grind
        have : send_time ≤ (tr.prefix comp_time).length := by grind
        grind[Trace.at?_le']
    . -- compromise before message
      apply Trace.prove_BaseAttackerKnows baseAttackerKnowledge tr
      . exact sent
      . simp[baseAttackerKnowledge, participantConfidentialityCompromised, participantConfidentialityCompromisedAt]
        refine ⟨comp_time, ?_⟩
        grind[Trace.EventLoggedAt_le']


@[grind .]
public
theorem authenticatedConfidentialMessageSent_participantCompromised_implies_attackerKnows
    [BytesFunctor]
    [ExecTraceTypes.Has ExecEntryT]
    [BaseAttackerKnowledge] [AttackerKnowledge]
    [BaseAttackerKnowledge.Has baseAttackerKnowledge]
    [BaseAttackerKnowledge.Has Compromise.baseAttackerKnowledge]
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : participantConfidentialityCompromised tr receiver
    → authenticatedConfidentialMessageSent tr sender receiver bytes
    → bytes.AttackerKnows tr
  := by
    intro comp sent
    simp[authenticatedConfidentialMessageSent] at sent
    obtain ⟨send_time, sent⟩ := sent
    obtain ⟨comp_time, comp⟩ := comp
    apply authenticatedConfidentialMessageSentAt_participantCompromisedAt_implies_attackerKnows
    exact comp
    exact sent
end


end Execution

section Proof

namespace Compromise

public
abbrev ProofEntryT := Event

public
instance: ErasableProofEntry ExecEntryT ProofEntryT := ErasableProofEntry.default ExecEntryT

public
instance: ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT where

public
instance
  [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes]
  : SubTraceInvariant ProofEntryT
where
  invariant _ _ := True

end Compromise

public
abbrev ProofEntryT := ExecEntryT

public
instance: ErasableProofEntry ExecEntryT ProofEntryT := ErasableProofEntry.default ExecEntryT

public
instance: ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT where


public
class CommunicationInvariants [BytesFunctor] [ExecTraceTypes] [ProofTraceTypes] where
  authenticatedConfidential : ProofTrace → Participant → Participant → Bytes → Prop

  authenticatedConfidential_later : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → authenticatedConfidential tr1 sender receiver payload →
    authenticatedConfidential tr2 sender receiver payload

grind_pattern [grind_later] CommunicationInvariants.authenticatedConfidential_later =>
tr1 ≤ tr2, CommunicationInvariants.authenticatedConfidential tr1 sender receiver payload


-- Label to represent compromising a participants communication.
-- If this label is corrupt, all messages sent to this participant
-- can be read.
public
def ConfidentialCommunicationLabel
  [ExecTraceTypes]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  (participant : Participant) : Label := {
  isCorrupt tr := participantConfidentialityCompromised tr participant
  isCorruptLater tr1 tr2 := participantConfidentialityCompromised_le tr1 tr2 participant
}

-- entry invariant
public
instance
  [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes] [BytesInvariants]
  [CommunicationInvariants]
  : SubTraceInvariant ProofEntryT
where
  invariant tr entry :=
      entry.payload.Publishable tr
    ∨ (entry.payload.KnowableBy (ConfidentialCommunicationLabel entry.receiver) tr
      ∧ (CommunicationInvariants.authenticatedConfidential tr entry.sender entry.receiver entry.payload))



-- if attacker learns bytes from entry,
-- then the bytes must be publishable
public
instance baseAttackerKnowledgeTheorem
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [CommunicationInvariants]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [TraceInvariant.Has ProofEntryT]:
  SubBaseAttackerKnowledgeTheorem ProofEntryT baseAttackerKnowledge
where
  pf trBefore entry b := by
    intro invBefore attackerKnows
    simp [SubTraceInvariant.invariant] at invBefore
    simp [baseAttackerKnowledge, ErasableProofEntry.erase] at attackerKnows
    let ⟨ b_eq_entry, comp ⟩ := attackerKnows
    unfold Bytes.Publishable
    constructor
    . grind
    . unfold Label.canFlow
      intro tr h_le _
      subst b
      simp at attackerKnows
      have : (ConfidentialCommunicationLabel entry.receiver).isCorrupt tr := by
        simp[ConfidentialCommunicationLabel]
        grind[participantConfidentialityCompromised_le]
      obtain ⟨ pub, invBefore ⟩ := invBefore
      . grind
      . have : (entry.payload.label trBefore).canFlow (ConfidentialCommunicationLabel entry.receiver) tr := by grind
        grind[Label.canFlow]
      done

public
instance Compromise.baseAttackerKnowledgeTheorem
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [CommunicationInvariants]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [ExecTraceTypes.Has  AuthenticatedConfidential.ExecEntryT]
  [ProofTraceTypes.Has AuthenticatedConfidential.ProofEntryT]
  [TraceInvariant.Has  AuthenticatedConfidential.ProofEntryT]:
  SubBaseAttackerKnowledgeTheorem Compromise.ProofEntryT Compromise.baseAttackerKnowledge
where
  pf trBefore entry b := by
    intro invBefore attackerKnows
    simp [SubTraceInvariant.invariant] at invBefore
    simp [baseAttackerKnowledge, ErasableProofEntry.erase] at attackerKnows
    cases e: entry
    . simp[e] at attackerKnows
      let ⟨ sender, i, sent ⟩ := attackerKnows
      constructor
      -- QUESTION: how to get send_entry SubTraceInvariant.invariant and hence bytes invariant?
      -- Can only get invariant for entry from premises
      . sorry
      . unfold Label.canFlow
        intro tr h_le _
        have : (ConfidentialCommunicationLabel entry.participant).isCorrupt tr := by
          simp[ConfidentialCommunicationLabel]
          simp[participantConfidentialityCompromised]
          -- cannot prove this because corruption event is not in trBefore
          sorry
        have : (b.label trBefore).canFlow (ConfidentialCommunicationLabel entry.participant) tr := by
          -- again, need send_entry invariant
          sorry
        grind[Label.canFlow]
    . simp[e] at attackerKnows
      done
    done




@[instance]
theorem compromiseParticipantAuthentication.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  (participant: Participant)
  : HoareTriple (compromiseParticipantAuthentication participant) (fun _ => True) (fun _ tr => participantAuthenticationCompromised tr.erase participant )
:= by
  unfold compromiseParticipantAuthentication
  let entry := Compromise.Event.Authentication participant
  step with ⟨ fun _ => entry ⟩ by
    simp[SubTraceInvariant.invariant, ErasableProofEntry.erase]
    trivial
  unfold participantAuthenticationCompromised participantAuthenticationCompromisedAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind

@[instance]
theorem compromiseParticipantConfidentiality.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  (participant: Participant)
  : HoareTriple (compromiseParticipantConfidentiality participant) (fun _ => True) (fun _ tr => participantConfidentialityCompromised tr.erase participant )
:= by
  unfold compromiseParticipantConfidentiality
  let entry := Compromise.Event.Confidentiality participant
  step with ⟨ fun _ => entry ⟩ by
    simp[SubTraceInvariant.invariant, ErasableProofEntry.erase]
    trivial
  unfold participantConfidentialityCompromised participantConfidentialityCompromisedAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind


@[instance]
public
theorem sendAuthenticatedConfidentialAttacker.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  (sender receiver: Participant)
  (msg: Bytes) (comp_handle: Nat)
  : HoareTriple
    (sendAuthenticatedConfidentialAttacker sender receiver msg comp_handle)
    (fun tr => msg.Publishable tr)
    (fun i tr => authenticatedConfidentialMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedConfidentialAttacker
  dsimp only
  -- getEntry
  step
  rename_i p; clear p
  -- guard
  step
  -- appendEntry
  let entry : ExecEntryT := ({sender, receiver, payload:=msg}:ExecEntryT)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ErasableProofEntry.erase, SubTraceInvariant.invariant]
    grind
  unfold authenticatedConfidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind

@[instance]
public
theorem sendAuthenticatedConfidential.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendAuthenticatedConfidential sender receiver msg)
    (fun tr => msg.Invariant tr
      -- has to be ensured by higher layer, mainly concerning message label
      ∧ (msg.label tr).canFlow (ConfidentialCommunicationLabel receiver) tr.erase
      ∧ CommunicationInvariants.authenticatedConfidential tr sender receiver msg)
    (fun i tr => authenticatedConfidentialMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedConfidential
  dsimp only
  -- appendEntry
  let entry : ExecEntryT := ({sender, receiver, payload:=msg}:ExecEntryT)
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ErasableProofEntry.erase, SubTraceInvariant.invariant]
    grind
  unfold authenticatedConfidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_erase_at?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  grind

public
abbrev receiveAuthenticatedConfidential.post
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  (sender receiver : Participant)
  (handle: Nat)
  (msg : Bytes) (tr:ProofTrace)
  := (msg.Invariant tr ∧
      (¬ msg.Publishable tr
        → ¬ participantConfidentialityCompromised tr.erase receiver
        → ¬ participantAuthenticationCompromised tr.erase sender
        → CommunicationInvariants.authenticatedConfidential tr sender receiver msg
      ) ∧
      (¬ participantAuthenticationCompromised tr.erase sender
        → authenticatedConfidentialMessageSentAt tr.erase sender receiver msg handle
      ))

variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]

public
theorem receiveAuthenticatedConfidential.post_le
  (sender receiver : Participant) (handle: Nat) (msg : Bytes) (tr1 tr2 : ProofTrace) :
  tr1 ≤ tr2 →
  receiveAuthenticatedConfidential.post sender receiver handle msg tr1 →
  receiveAuthenticatedConfidential.post sender receiver handle msg tr2
:= by
  simp[receiveAuthenticatedConfidential.post]
  intro le first
  grind[grind_later]

-- grind_pattern[grind_later] receiveAuthenticatedConfidential.post_le =>
-- tr1 ≤ tr2, receiveAuthenticatedConfidential.post sender receiver handle msg tr1

variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]


@[instance]
public
theorem receiveAuthenticatedConfidential.proof
  (sender receiver : Participant)
  (handle: Nat)
  : HoareTriple
    (receiveAuthenticatedConfidential sender receiver handle)
    (fun _ => True)
    (fun msg tr => receiveAuthenticatedConfidential.post sender receiver handle msg tr)
:= by
  apply HoareTriple.mk
  unfold receiveAuthenticatedConfidential
  -- getEntry
  step
  -- postcondition of getEntry
  have h_entry : ∃ proofEntry:ProofEntryT,
      entry = ErasableProofEntry.erase proofEntry ∧
      SubTraceInvariant.invariant (tr.prefix handle) proofEntry ∧
      tr.at? handle = some proofEntry := by grind
  obtain ⟨ proof_entry, h_entry ⟩ := h_entry
  have : proof_entry = entry := by
    simp[ErasableProofEntry.erase] at h_entry
    grind
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  have entry_at_handle : tr.erase.at? handle = some entry := by
    simp[Trace.at?_eq_some, ErasableProofEntry.erase] at h_entry
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  clear h_entry
  -- guard
  step
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : SubTraceInvariant.invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    rewrite[←TraceInvariant.Has.inv_commutes (ProofEntryT := ProofEntryT)]
    rewrite[TraceInvariant.Has.inv_commutes]
    grind[Trace.at?_eq_some, Trace.invariant_at, TraceInvariant.Has.inv_commutes]
  simp[SubTraceInvariant.invariant] at entry_inv
  have : x = proof_entry.payload := by grind
  have : x.Invariant tr := by grind
  refine ⟨by grind, ?_,?_⟩
  . grind[CommunicationInvariants.authenticatedConfidential_later]
  . intro h_nauth_comp
    subst x
    simp[authenticatedConfidentialMessageSentAt]
    grind[ExecEntryT]


@[instance]
public
theorem receiveAuthenticatedConfidentialAttacker.proof
  (sender receiver : Participant)
  (handle comp_handle: Nat)
  : HoareTriple
    (receiveAuthenticatedConfidentialAttacker sender receiver handle comp_handle)
    (fun _ => True)
    (fun msg tr => receiveAuthenticatedConfidential.post sender receiver handle msg tr)
:= by
  apply HoareTriple.mk
  unfold receiveAuthenticatedConfidentialAttacker
  -- getEntry
  step
  rename_i p; clear p
  -- guard
  step
  -- getEntry
  step
  -- postcondition of getEntry
  have h_entry : ∃ proofEntry:ProofEntryT,
      entry = ErasableProofEntry.erase proofEntry ∧
      SubTraceInvariant.invariant (tr.prefix handle) proofEntry ∧
      tr.at? handle = some proofEntry := by grind
  obtain ⟨ proof_entry, h_entry ⟩ := h_entry
  have : proof_entry = entry := by
    simp[ErasableProofEntry.erase] at h_entry
    grind
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  have entry_at_handle : tr.erase.at? handle = some entry := by
    simp[Trace.at?_eq_some, ErasableProofEntry.erase] at h_entry
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  clear h_entry
  -- guard
  step
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : SubTraceInvariant.invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    rewrite[←TraceInvariant.Has.inv_commutes (ProofEntryT := ProofEntryT)]
    rewrite[TraceInvariant.Has.inv_commutes]
    grind[Trace.at?_eq_some, Trace.invariant_at, TraceInvariant.Has.inv_commutes]
  simp[SubTraceInvariant.invariant] at entry_inv
  have : x = proof_entry.payload := by grind
  have : x.Invariant tr := by grind
  refine ⟨by grind, ?_,?_⟩
  . grind[CommunicationInvariants.authenticatedConfidential_later]
  . intro h_nauth_comp
    subst x
    simp[authenticatedConfidentialMessageSentAt]
    grind[ExecEntryT]


end Proof


section Reachability


@[expose]
public section

variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT] [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]


def sendAuthenticatedConfidentialAttacker.reachability: ReachabilityConfig where
  Input := Participant × Participant × Bytes × Nat
  -- knowledge of message and compromisation of sender
  PreCond input tr := input.snd.snd.fst.AttackerKnows tr
  step input := ⟨ _, sendAuthenticatedConfidentialAttacker input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd ⟩

def receiveAuthenticatedConfidentialAttacker.reachability: ReachabilityConfig where
  Input := Participant × Participant × Nat × Nat
  -- compromisation of receiver
  PreCond _ _ := True -- participantConfidentialityCompromised tr input.snd.fst
  step input := ⟨ _, receiveAuthenticatedConfidentialAttacker input.fst input.snd.fst input.snd.snd.fst input.snd.snd.snd ⟩

def compromiseParticipantAuthentication.reachability: ReachabilityConfig := .make compromiseParticipantAuthentication
def compromiseParticipantConfidentiality.reachability: ReachabilityConfig := .make compromiseParticipantConfidentiality

end


section

variable
  [ExecTraceTypes]
  [ExecTraceTypes.Has Compromise.ExecEntryT]

omit [BytesFunctor]

-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipantAuthentication
public
theorem compromiseParticipantAuthentication.preservesReachability
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has reachability config]
  (participant : Participant)
  : (compromiseParticipantAuthentication participant).PreservesReachability config (fun _x => True) (fun i tr => participantAuthenticationCompromisedAt tr participant i) := by
  -- don't want a generic preservesReachability for appendEntry as it would require having appendEntry.reachability in
  -- in the global transition system. Instead, do the proof manually.
  intro tr h_reach h_pre
  dsimp only[participantAuthenticationCompromisedAt]
  constructor
  . have := Traceful.PreservesReachability_base compromiseParticipantAuthentication.reachability config participant tr h_reach (by trivial)
    exact this.1
  . simp only [compromiseParticipantAuthentication, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append]

public
theorem compromiseParticipantConfidentiality.preservesReachability
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has reachability config]
  (participant : Participant)
  : (compromiseParticipantConfidentiality participant).PreservesReachability config (fun _x => True) (fun i tr => participantConfidentialityCompromisedAt tr participant i) := by
  intro tr h_reach h_pre
  dsimp only[participantConfidentialityCompromisedAt]
  constructor
  . have := Traceful.PreservesReachability_base compromiseParticipantConfidentiality.reachability config participant tr h_reach (by trivial)
    exact this.1
  . simp
    simp only [compromiseParticipantConfidentiality, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append]

public
theorem sendAuthenticatedConfidentialAttacker.preservesReachability
  [BytesFunctor]
  [ExecTraceTypes.Has ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  [BaseAttackerKnowledge.Has baseAttackerKnowledge]
  [BaseAttackerKnowledge.Has Compromise.baseAttackerKnowledge]
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has reachability config]
  (sender receiver : Participant) (bytes : Bytes) (comp_handle: Nat)
  : (sendAuthenticatedConfidentialAttacker sender receiver bytes comp_handle).PreservesReachability config
    (fun tr => bytes.AttackerKnows tr)
    (fun i tr => authenticatedConfidentialMessageSentAt tr sender receiver bytes i) := by
  intro tr h_reach h_pre

  constructor
  . have := Traceful.PreservesReachability_base sendAuthenticatedConfidentialAttacker.reachability config (sender, receiver, bytes, comp_handle) tr h_reach (by grind[sendAuthenticatedConfidentialAttacker.reachability])
    exact this.1
  . simp only [sendAuthenticatedConfidentialAttacker, authenticatedConfidentialMessageSentAt, appendEntry, Traceful.run_bind, Traceful.run_mk]
    grind[Trace.at?_append]

public
theorem receiveAuthenticatedConfidentialAttacker.preservesReachability
  [BytesFunctor]
  [ExecTraceTypes.Has ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  [BaseAttackerKnowledge.Has baseAttackerKnowledge]
  [BaseAttackerKnowledge.Has Compromise.baseAttackerKnowledge]
  (config : ReachabilityConfig)
  (sender receiver : Participant) (handle comp_handle: Nat)
  : (receiveAuthenticatedConfidentialAttacker sender receiver handle comp_handle).PreservesReachability config
    (fun tr => participantConfidentialityCompromised tr receiver)
    (fun bytes tr => bytes.AttackerKnows tr) := by
  dsimp only [receiveAuthenticatedConfidentialAttacker, Traceful.PreservesReachability]
  intro tr h_reach h_pre

  apply Traceful.PreservesReachabilityFrom_bind
  . apply getEntryExtended.preservesReachability
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom_bind
  . apply guard_preservesReachability
  . assumption
  . grind
  intro _ tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom_bind
  . apply getEntryExtended.preservesReachability
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  have sent_at : authenticatedConfidentialMessageSentAt tr entry.sender entry.receiver entry.payload handle := by
    simp[authenticatedConfidentialMessageSentAt]
    grind[ExecEntryT]

  apply Traceful.PreservesReachabilityFrom_bind
  . apply guard_preservesReachability
  . assumption
  . grind
  intro _ tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom_bind
  . apply guard_preservesReachability
  . assumption
  . grind
  intro _ tr h_post h_reach h_le

  have : participantConfidentialityCompromised tr receiver := by
    grind[participantConfidentialityCompromised_le]

  have : authenticatedConfidentialMessageSentAt tr sender receiver entry.payload handle := by
    grind[authenticatedConfidentialMessageSentAt_le]
  have sent : authenticatedConfidentialMessageSent tr sender receiver entry.payload := by
    grind

  apply Traceful.PreservesReachabilityFrom_pure
  . assumption
  . -- entry.payload.AttackerKnows tr, should follow from above
    apply authenticatedConfidentialMessageSent_participantCompromised_implies_attackerKnows
    . assumption
    . exact sent
  done


variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT] [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT] [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]

-- analogous to LongTermKeys
@[expose]
public
def reachability.internal (i:Fin 4) : ReachabilityConfig := match i with
  | 0 => compromiseParticipantAuthentication.reachability
  | 1 => compromiseParticipantConfidentiality.reachability
  | 2 => receiveAuthenticatedConfidentialAttacker.reachability
  | 3 => sendAuthenticatedConfidentialAttacker.reachability


@[expose]
public
def reachability : ReachabilityConfig :=
  .combine reachability.internal


-- required in order to use the individual configs directly
public instance: ReachabilityConfig.HasStep compromiseParticipantAuthentication.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 0) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep compromiseParticipantConfidentiality.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 1) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep receiveAuthenticatedConfidentialAttacker.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 2) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep sendAuthenticatedConfidentialAttacker.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 3) (.combine (reachability.internal))


variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [BaseAttackerKnowledge]
  [BaseAttackerKnowledgeTheorem]
  [AttackerKnowledgeTheorem]

public instance: ReachableImpliesInvariant compromiseParticipantAuthentication.reachability where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipantAuthentication.proof participant).pf
    unfold hoareTriple at *
    unfold compromiseParticipantAuthentication.reachability
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: ReachableImpliesInvariant compromiseParticipantConfidentiality.reachability where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipantConfidentiality.proof participant).pf
    unfold hoareTriple at *
    unfold compromiseParticipantConfidentiality.reachability
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: ReachableImpliesInvariant receiveAuthenticatedConfidentialAttacker.reachability where
  pf input := by
    have ⟨ sender, receiver, handle, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (receiveAuthenticatedConfidentialAttacker.proof sender receiver handle comp_handle).pf
    unfold hoareTriple at *
    unfold receiveAuthenticatedConfidentialAttacker.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind

public instance: ReachableImpliesInvariant sendAuthenticatedConfidentialAttacker.reachability where
  pf input := by
    have ⟨ sender, receiver, payload, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (sendAuthenticatedConfidentialAttacker.proof sender receiver payload comp_handle).pf
    unfold hoareTriple at *
    unfold sendAuthenticatedConfidentialAttacker.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    intro tr attknows inv
    grind[Bytes.AttackerKnows_implies_Publishable]

public instance: ∀ i, ReachableImpliesInvariant (reachability.internal i)
  | 0 => inferInstanceAs <| ReachableImpliesInvariant compromiseParticipantAuthentication.reachability
  | 1 => inferInstanceAs <| ReachableImpliesInvariant compromiseParticipantConfidentiality.reachability
  | 2 => inferInstanceAs <| ReachableImpliesInvariant receiveAuthenticatedConfidentialAttacker.reachability
  | 3 => inferInstanceAs <| ReachableImpliesInvariant sendAuthenticatedConfidentialAttacker.reachability

public instance: ReachableImpliesInvariant (reachability) := inferInstanceAs (ReachableImpliesInvariant (.combine reachability.internal))

end


end Reachability

end DY.Communication.AuthenticatedConfidential
