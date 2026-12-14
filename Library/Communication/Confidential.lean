module

public import DY.Trace
public import DY.Bytes
public import DY.Label.Basic
public import DY.Actions.PersistentLocalState
import DY.Meta.Step

import all DY.Trace.BaseAttackerKnowledge
import all DY.Trace.Invariant
import all DY.Trace.Manipulation
import all DY.Actions.ProtocolEvent

public import DyleanExtensions.Trace.Basic
public import DyleanExtensions.Trace.Reachability
public import DyleanExtensions.Manipulation
public import DyleanExtensions.ProtocolEvent

namespace DY.Communication.Confidential

variable [BytesFunctor]

section Execution

public
structure ExecEntryT where
  payload : Bytes
  sender : Participant
  receiver : Participant
  deriving DecidableEq

public
instance [Repr Bytes] : Repr ExecEntryT where
  reprPrec e _ := "communication: " ++ (repr e.payload) ++ " (" ++ e.sender ++ " → " ++ e.receiver ++ ")"


section compromise
namespace Compromise

public
structure CommunicationCompromiseEvent where
  participant: Participant
  deriving DecidableEq

public
instance : Repr CommunicationCompromiseEvent where
  reprPrec e _ := "compromised: " ++ e.participant

public
abbrev ExecEntryT := CommunicationCompromiseEvent

end Compromise


namespace AttackerLearns

public
structure ExecEntryT where
  compromise_handle : Nat
  deriving DecidableEq

public
instance : Repr ExecEntryT where
  reprPrec _ _ := "attacker learns confidential messages"

end AttackerLearns





variable [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT] -- [ExecTraceTypes.Has Compromise.ExecEntryT2]

-- public
-- def getOptionalEntry
--   [ExecTraceTypes] {EntryT: Type} [ExecTraceTypes.Has EntryT]
--   (timestamp: Nat)
--   : Traceful (Option EntryT)
-- :=
--   Traceful.mk (fun tr =>
--     let result := tr.at? timestamp
--     (some result, ⟨ tr, by grind ⟩ )
--   )

public
def compromiseParticipant [ExecTraceTypes.Has AttackerLearns.ExecEntryT]
  (participant : Participant): Traceful Nat := do
  let r ← appendEntry (Compromise.CommunicationCompromiseEvent.mk participant)
  -- for h_ : i in 0...r do
  --   let entry : Option Confidential.ExecEntryT ← getOptionalEntry i
  --   -- PersistentGlobalState implements compromise by putting state onto Network.
  --   -- Here, add entries to trace again, in order for the baseAttackerKnowledge to be updated.
  --   if h : entry.isSome then
  --     let _ ← appendEntry (entry.get (by assumption))
  let _ ← appendEntry ({compromise_handle:=r} : AttackerLearns.ExecEntryT)
  return r

@[expose]
public
def participantCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.at? i = some (Compromise.CommunicationCompromiseEvent.mk participant)

@[expose]
public
def participantCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantCompromisedAt tr participant i

omit [BytesFunctor]
@[grind .]
public
theorem participantCompromisedAt_implies_participantCompromised
  (tr : ExecTrace) (participant : Participant) (i : Nat) :
    participantCompromisedAt tr participant i → participantCompromised tr participant
  := by
    grind[participantCompromised]

end compromise


variable [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT]

public
def sendConfidentialAttacker (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: ExecEntryT)
  appendEntry entry

public
def receiveConfidentialAttacker [ExecTraceTypes.Has Compromise.ExecEntryT] (_sender receiver : Participant) (handle: Nat) (comp_handle: Nat): Traceful Bytes := do
  let comp_entry: Compromise.ExecEntryT ← getEntryExtended comp_handle
  guard (comp_entry.participant = receiver)
  let entry: ExecEntryT ← getEntryExtended handle
  guard (entry.receiver = receiver)
  return entry.payload

public
def sendConfidential (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: ExecEntryT)
  appendEntry entry

public
def receiveConfidential (_sender receiver : Participant) (handle: Nat): Traceful Bytes := do
  let entry: ExecEntryT ← getEntryExtended handle
  guard (entry.receiver = receiver)
  return entry.payload

-- definitions like MessageSentAt from Network.lean
@[expose]
public
def confidentialMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat) :=
  tr.at? i = some (ExecEntryT.mk bytes sender receiver)

@[expose, simp]
public
def confidentialMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  exists i, confidentialMessageSentAt tr sender receiver bytes i


public
theorem confidentialMessageSentAt_le (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → confidentialMessageSentAt tr1 sender receiver bytes i
    → confidentialMessageSentAt tr2 sender receiver bytes i
  := by
    unfold confidentialMessageSentAt
    grind[Trace.at?_le]

grind_pattern [grind_later] confidentialMessageSentAt_le =>
tr1 ≤ tr2, confidentialMessageSentAt tr1 sender receiver bytes i

public
theorem confidentialMessageSentAt_le' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → confidentialMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length
    → confidentialMessageSentAt tr1 sender receiver bytes i
  := by
      unfold confidentialMessageSentAt
      grind[Trace.at?_eq_some]

grind_pattern [grind_later] confidentialMessageSentAt_le' =>
tr1 ≤ tr2, i < tr1.length, confidentialMessageSentAt tr1 sender receiver bytes i

public
theorem confidentialMessageSent_le (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2
    → confidentialMessageSent tr1 sender receiver bytes
    → confidentialMessageSent tr2 sender receiver bytes
  := by
    unfold confidentialMessageSent
    have := confidentialMessageSentAt_le tr1 tr2 sender receiver bytes
    grind[confidentialMessageSentAt_le]

grind_pattern [grind_later] confidentialMessageSent_le => tr1 ≤ tr2, confidentialMessageSent tr1 sender receiver bytes

variable [ExecTraceTypes.Has Compromise.ExecEntryT]
omit [BytesFunctor]

public
theorem participantCompromisedAt_le
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantCompromisedAt tr1 participant i → participantCompromisedAt tr2 participant i
  := by unfold participantCompromisedAt; grind

grind_pattern [grind_later] participantCompromisedAt_le => tr1 ≤ tr2, participantCompromisedAt tr1 participant i


public
theorem participantCompromised_le
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantCompromised tr1 participant → participantCompromised tr2 participant
    := by unfold participantCompromised participantCompromisedAt; grind

grind_pattern [grind_later] participantCompromised_le => tr1 ≤ tr2, participantCompromised tr1 participant












end Execution

section Proof

public
abbrev ProofEntryT := ExecEntryT

public
instance: ErasableProofEntry ExecEntryT ProofEntryT := ErasableProofEntry.default ExecEntryT

public
instance: ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT where


public
class CommunicationInvariants [BytesFunctor] [ExecTraceTypes] [ProofTraceTypes] where
  confidential : ProofTrace → Participant → Participant → Bytes → Prop

  confidential_later : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → confidential tr1 sender receiver payload →
    confidential tr2 sender receiver payload

grind_pattern [grind_later] CommunicationInvariants.confidential_later =>
tr1 ≤ tr2, CommunicationInvariants.confidential tr1 sender receiver payload


-- Label to represent compromising a participants communication.
-- If this label is corrupt, all messages sent to this participant
-- can be read.
public
def CommunicationLabel
  [ExecTraceTypes]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  (participant : Participant) : Label := {
  isCorrupt tr := participantCompromised tr participant
  isCorruptLater tr1 tr2 := participantCompromised_le tr1 tr2 participant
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
      -- TODO: allow transfer of publishable messages. Then invariant does not hold.
      -- this has to be handled here in order for attacker send function to work.
      entry.payload.Publishable tr
    ∨ (entry.payload.KnowableBy (CommunicationLabel entry.receiver) tr
    ∧ (CommunicationInvariants.confidential tr entry.sender entry.receiver entry.payload))



namespace Compromise

public
abbrev ProofEntryT := ExecEntryT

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
  invariant _tr _entry :=
      -- TODO: allow transfer of publishable messages. Then invariant does not hold.
      -- this has to be handled here in order for attacker send function to work.
      True

end Compromise

namespace AttackerLearns

public
abbrev ProofEntryT := ExecEntryT

public
instance: ErasableProofEntry ExecEntryT ProofEntryT := ErasableProofEntry.default ExecEntryT

public
instance: ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT where

public
instance
  [ExecTraceTypes] [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  : SubTraceInvariant ProofEntryT
where
  invariant tr entry :=
      -- compromise was added directly prior
      ∃ comp, (tr.at? entry.compromise_handle : Option Compromise.ExecEntryT) = some comp

end AttackerLearns







section AttackerKnows

-- compromise before message
public
def baseAttackerKnowledge [ExecTraceTypes] [ExecTraceTypes.Has Compromise.ExecEntryT]: SubBaseAttackerKnowledge ExecEntryT where
  attackerKnows tr entry msg := entry.payload = msg ∧ (participantCompromised tr entry.receiver)

-- message before compromise
public
def Compromise.baseAttackerKnowledge
  [ExecTraceTypes]
  [ExecTraceTypes.Has Confidential.ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
: SubBaseAttackerKnowledge Compromise.ExecEntryT where
  attackerKnows tr entry msg := ∃ sender, confidentialMessageSent tr sender entry.participant msg

-- message before compromise
public
def AttackerLearns.baseAttackerKnowledge
  [ExecTraceTypes] [ExecTraceTypes.Has Confidential.ExecEntryT] [ExecTraceTypes.Has Compromise.ExecEntryT] [ExecTraceTypes.Has AttackerLearns.ExecEntryT]
  : SubBaseAttackerKnowledge ExecEntryT where
  attackerKnows tr entry msg :=
  ∃ (comp_entry : Compromise.ExecEntryT),
  (tr.at? entry.compromise_handle : Option Compromise.ExecEntryT) = some comp_entry ∧
  ∃ sender, confidentialMessageSent tr sender comp_entry.participant msg

variable
    [ExecTraceTypes]
    [ExecTraceTypes.Has ExecEntryT]
    [ExecTraceTypes.Has Compromise.ExecEntryT]
    [BaseAttackerKnowledge] [AttackerKnowledge]
    [BaseAttackerKnowledge.Has baseAttackerKnowledge]
    [BaseAttackerKnowledge.Has Compromise.baseAttackerKnowledge]

-- TODO: check PeristentLocalState
@[grind .]
public
theorem confidentialMessageSentAt_participantCompromisedAt_implies_attackerKnows
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (send_time comp_time : Nat)
  : participantCompromisedAt tr receiver comp_time
    → confidentialMessageSentAt tr sender receiver bytes send_time
    → bytes.AttackerKnows tr
  := by
    intro comp sent
    simp[confidentialMessageSentAt] at sent
    simp[participantCompromisedAt] at comp
    have : send_time ≠ comp_time := by
      -- QUESTION:
      -- different types of entries => indices differ
      intro
      have cle: comp_time < tr.length := by grind
      have sle: send_time < tr.length := by grind
      have : tr.at comp_time (by grind) = tr.at send_time (by grind) := by grind
      have : (tr.at? comp_time : Option Compromise.CommunicationCompromiseEvent) = tr.at? send_time := by grind
      unfold Trace.at? at *
      simp only[cle] at comp this
      simp only[sle] at sent this
      rw[comp] at this
      sorry

      --  -- requires that there is no way to project ExecTrace.Entry to both ExecEntryT and Compromise.ExecEntryT
      --  simp[Trace.at?_eq_some] at sent
      --  let ⟨h_i_sent, sent⟩ := sent
      --  simp[Trace.at?_eq_some] at comp
      --  let ⟨h_i_comp, comp⟩ := comp
      --  have : (tr.at? send_time : Option ExecEntryT).isSome := by
      --    sorry
      --  have : (tr.at? comp_time : Option ExecEntryT).isNone := by
      --    simp[Trace.at?, h_i_comp, Option.isNone]
      --    rw[comp]
      --    sorry
      --  grind

    apply Bytes.AttackerKnows.prove_from_base
    by_cases (send_time < comp_time)
    . -- message before compromise
      apply Trace.prove_BaseAttackerKnows Compromise.baseAttackerKnowledge tr
      . exact comp
      . simp[Compromise.baseAttackerKnowledge, confidentialMessageSentAt]
        refine ⟨sender, send_time, ?_⟩
        have : tr.prefix send_time ≤ tr.prefix comp_time := by grind
        have : send_time ≤ (tr.prefix comp_time).length := by grind
        grind[Trace.at?_le']
    . -- compromise before message
      apply Trace.prove_BaseAttackerKnows baseAttackerKnowledge tr
      . exact sent
      . simp[baseAttackerKnowledge, participantCompromised, participantCompromisedAt]
        refine ⟨comp_time, ?_⟩
        grind[Trace.EventLoggedAt_le']


@[grind .]
public
theorem confidentialMessageSent_participantCompromised_implies_attackerKnows
    (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : participantCompromised tr receiver
    → confidentialMessageSent tr sender receiver bytes
    → bytes.AttackerKnows tr
  := by
    intro comp sent
    simp[confidentialMessageSent] at sent
    obtain ⟨send_time, sent⟩ := sent
    obtain ⟨comp_time, comp⟩ := comp
    apply confidentialMessageSentAt_participantCompromisedAt_implies_attackerKnows
    exact comp
    exact sent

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
      have : (CommunicationLabel entry.receiver).isCorrupt tr := by
        grind[CommunicationLabel, participantCompromised_le]
      obtain pub | invBefore := invBefore
      . grind
      . have : (entry.payload.label trBefore).canFlow (CommunicationLabel entry.receiver) tr := by grind
        grind[Label.canFlow]
      done

public
instance Compromise.baseAttackerKnowledgeTheorem
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [ExecTraceTypes.Has  Confidential.ExecEntryT]
  [ProofTraceTypes.Has Confidential.ProofEntryT]
  [SubTraceInvariant   Confidential.ProofEntryT]
  [TraceInvariant.Has  Confidential.ProofEntryT]
  [ExecTraceTypes.Has  Compromise.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has  Compromise.ProofEntryT]
  [CommunicationInvariants]
  : SubBaseAttackerKnowledgeTheorem Compromise.ProofEntryT Compromise.baseAttackerKnowledge
where
  pf trBefore entry b := by
    intro invBefore attackerKnows
    simp [SubTraceInvariant.invariant] at invBefore
    simp [baseAttackerKnowledge, ErasableProofEntry.erase] at attackerKnows
    let ⟨ sender, i, sent ⟩ := attackerKnows

    let send_entry : Confidential.ExecEntryT := {sender, receiver:=entry.participant, payload:=b}
    let send_entry_at : trBefore.at? i = some send_entry := by
      simp[confidentialMessageSentAt] at sent
      simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase] at sent
      simp[Trace.at?_eq_some]
      grind

    let trp := (trBefore.append entry)
    let tr := (trBefore.erase.append entry)
    have : trBefore ≤ trp := by grind[Trace.append_le]

    have : trp.erase = tr := by
      unfold trp tr
      rw[Trace.erase_append]
      simp[ErasableProofEntry.erase]

    have : participantCompromised tr entry.participant := by
      have : tr.at? trBefore.length = some entry := by
        grind[Trace.at?_append]
      simp[participantCompromised, participantCompromisedAt]
      refine ⟨trBefore.length, ?_⟩
      subst tr
      grind[CommunicationCompromiseEvent]

    -- QUESTION: can only prove this (hopefully)
    have : b.Publishable trp := by
      unfold Bytes.Publishable
      constructor
      . -- QUESTION: how to get invariant
        sorry
      . unfold Label.canFlow
        intro tr h_le _
        have : (CommunicationLabel entry.participant).isCorrupt tr := by grind[CommunicationLabel]
        have : (send_entry.payload.label trBefore).canFlow (CommunicationLabel send_entry.receiver) tr := by sorry
        have : (send_entry.payload.label trBefore).isCorrupt tr := by sorry
        have : b = send_entry.payload := by grind
        rw [this]
        have := Label.isCorruptLater (send_entry.payload.label trp) trBefore.erase trp.erase (by grind) (by sorry)
        grind
    sorry

public
instance AttackerLearns.baseAttackerKnowledgeTheorem
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant] [BytesInvariants]
  [ExecTraceTypes.Has  Confidential.ExecEntryT]
  [ProofTraceTypes.Has Confidential.ProofEntryT]
  [SubTraceInvariant   Confidential.ProofEntryT]
  [TraceInvariant.Has  Confidential.ProofEntryT]
  [ExecTraceTypes.Has  Compromise.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has  Compromise.ProofEntryT]
  [ExecTraceTypes.Has  AttackerLearns.ExecEntryT]
  [ProofTraceTypes.Has AttackerLearns.ProofEntryT]
  [TraceInvariant.Has  AttackerLearns.ProofEntryT]
  [CommunicationInvariants]
  : SubBaseAttackerKnowledgeTheorem AttackerLearns.ProofEntryT AttackerLearns.baseAttackerKnowledge
where
  pf trBefore entry b := by
    intro invBefore attackerKnows
    simp [SubTraceInvariant.invariant] at invBefore
    simp [AttackerLearns.baseAttackerKnowledge, ErasableProofEntry.erase] at attackerKnows
    let ⟨ comp_entry, comp_entry_at, sender, send_handle, sent ⟩ := attackerKnows
    let send_entry : Confidential.ExecEntryT := { payload := b, sender := sender, receiver := comp_entry.participant }

    unfold Bytes.Publishable
    constructor
    . -- get this from trace invariant of other entries?
      sorry
    . unfold Label.canFlow
      intro tr h_le _
      have : (CommunicationLabel comp_entry.participant).isCorrupt tr := by
        simp[CommunicationLabel, participantCompromised, participantCompromisedAt]
        refine ⟨entry.compromise_handle, ?_⟩
        have := Trace.at?_le (EntryT:=Compromise.ExecEntryT) trBefore.erase tr entry.compromise_handle (by grind)
        rw[comp_entry_at] at this
        simp at this
        exact this

      obtain ⟨comp, comp_at⟩ := invBefore
      sorry
      -- grind[CommunicationLabel.isCorrupt]
      done


end AttackerKnows


@[instance]
theorem compromiseParticipant.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has AttackerLearns.ExecEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [ProofTraceTypes.Has AttackerLearns.ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [TraceInvariant.Has AttackerLearns.ProofEntryT]
  (participant: Participant)
  : HoareTriple (compromiseParticipant participant) (fun _ => True) (fun c tr => participantCompromisedAt tr.erase participant c)
:= by
  unfold compromiseParticipant
  let entry : Compromise.ProofEntryT := {participant}
  step with ⟨ fun _ => entry ⟩ by
    simp[SubTraceInvariant.invariant, ErasableProofEntry.erase]
    grind

  let learns : AttackerLearns.ProofEntryT := {compromise_handle:=r}
  step with ⟨fun _ => learns⟩ by
    simp[SubTraceInvariant.invariant, ErasableProofEntry.erase]
    grind

  step

  -- TODO: make reusable?
  have h_at?_r : tr.at? r = some entry := by assumption
  have : tr.erase.at? r = some entry := by
    simp[Trace.at?_eq_some] at h_at?_r
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind
  simp[participantCompromisedAt]
  grind




theorem entry_at_implies_erase_entry_at
  [ExecTraceTypes] [ProofTraceTypes] [ExecTraceTypes.Has ProofEntryT] [ProofTraceTypes.Has ProofEntryT]
  (tr : ProofTrace) (x:Nat) (entry: ProofEntryT)
  (h_at?_x : tr.at? x = some entry)
  : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some] at h_at?_x
    simp[Trace.at?_eq_some, Trace.erase_at, ProofTrace.Entry.erase_eq_imp_exists, ErasableProofEntry.erase]
    grind

variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [TraceInvariant.Has ProofEntryT]

-- QUESTION: warning seems to be false positive, step fails if BytesInvariantsProofs missing
@[instance]
public
theorem sendConfidential.proof
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendConfidential sender receiver msg)
    (fun tr => msg.Invariant tr
      -- has to be ensured by higher layer, mainly concerning message label
      ∧ (msg.label tr).canFlow (CommunicationLabel receiver) tr.erase
      ∧ CommunicationInvariants.confidential tr sender receiver msg)
    (fun i tr => confidentialMessageSentAt tr.erase sender receiver msg i)
  := by
    apply HoareTriple.mk
    unfold sendConfidential
    dsimp only
    -- appendEntry
    let entry : ProofEntryT := {sender, receiver, payload:=msg}
    step with ⟨ fun _ => entry ⟩ by
      simp_all [ErasableProofEntry.erase, SubTraceInvariant.invariant]
      grind
    unfold confidentialMessageSentAt
    have h_at?_x : tr.at? x = some entry := by assumption
    grind[entry_at_implies_erase_entry_at]

@[instance]
public
theorem receiveConfidential.proof
  (sender receiver : Participant)
  (handle: Nat)
  : HoareTriple
    (receiveConfidential sender receiver handle)
    (fun _ => True)
    (fun msg tr =>
      msg.Publishable tr ∨ (
        msg.Invariant tr ∧
        -- we don't know if the message actually came from the expected sender
        ∃ sender', CommunicationInvariants.confidential tr sender' receiver msg
      )
    )
:= by
  apply HoareTriple.mk
  unfold receiveConfidential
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
  clear h_entry
  -- guard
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
  obtain ⟨ pub, entry_inv ⟩ := entry_inv
  . grind
  . right
    refine ⟨ ?_, entry.sender, ?_ ⟩
    . grind
    . grind[CommunicationInvariants.confidential_later]


variable
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT] in

@[instance]
public
theorem receiveConfidentialAttacker.proof
  [ExecEntryAssociatedWithProofEntry Compromise.ExecEntryT Compromise.ProofEntryT]
  (sender receiver : Participant)
  (handle comp_handle: Nat)
  : HoareTriple
    (receiveConfidentialAttacker sender receiver handle comp_handle)
    (fun _ => True)
    (fun msg tr =>
      msg.Publishable tr ∨ (
        msg.Invariant tr ∧
        -- we don't know if the message actually came from the expected sender
        ∃ sender', CommunicationInvariants.confidential tr sender' receiver msg
      )
    )
:= by
  apply HoareTriple.mk
  unfold receiveConfidentialAttacker
  -- getEntry
  step
  -- postcondition of getEntry
  obtain ⟨ proof_entry, h_entry ⟩ : ∃ proofEntry:Compromise.ProofEntryT,
      comp_entry = ErasableProofEntry.erase proofEntry ∧
      tr.at? comp_handle = some proofEntry := by grind
  have : proof_entry = comp_entry := by
    simp[ErasableProofEntry.erase] at h_entry
    grind
  rename_i p; clear p
  have : tr.at? comp_handle = some proof_entry := by grind
  clear h_entry
  -- guard
  step
  -- getEntry
  step
  -- postcondition of getEntry
  obtain ⟨ proof_entry, h_entry ⟩ : ∃ proofEntry:ProofEntryT,
      entry = ErasableProofEntry.erase proofEntry ∧
      tr.at? handle = some proofEntry := by grind
  have : proof_entry = entry := by
    simp[ErasableProofEntry.erase] at h_entry
    grind
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  clear h_entry
  -- guard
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
  obtain ⟨ pub, entry_inv ⟩ := entry_inv
  . grind
  . right
    refine ⟨ ?_, entry.sender, ?_ ⟩
    . grind
    . grind[CommunicationInvariants.confidential_later]



-- cannot omit as step would fail
-- omit [BytesInvariantsProofs]

@[instance]
public
theorem sendConfidentialAttacker.proof
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendConfidentialAttacker sender receiver msg)
    (fun tr => msg.Publishable tr)
    (fun i tr => confidentialMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendConfidentialAttacker
  dsimp only
  -- appendEntry
  let entry : ProofEntryT := {sender, receiver, payload:=msg}
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ErasableProofEntry.erase, SubTraceInvariant.invariant]
    grind
  unfold confidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  grind[entry_at_implies_erase_entry_at]

end Proof


section Reachability





@[expose]
public section

variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]   [ExecTraceTypes.Has Compromise.ExecEntryT]   [ExecTraceTypes.Has AttackerLearns.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT] [ProofTraceTypes.Has Compromise.ProofEntryT] [ProofTraceTypes.Has AttackerLearns.ProofEntryT]
  [TraceInvariant.Has ProofEntryT]  [TraceInvariant.Has Compromise.ProofEntryT]  [TraceInvariant.Has AttackerLearns.ProofEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]

-- not added to global transition system
def sendConfidential.reachability: ReachabilityConfig where
  Input := Participant × Participant × Bytes
  PreCond _input _tr := True
  step input := ⟨ _, sendConfidential input.fst input.snd.fst input.snd.snd ⟩

-- not added to global transition system
def receiveConfidential.reachability: ReachabilityConfig where
  Input := Participant × Participant × Nat
  PreCond input tr := participantCompromised tr input.snd.fst ∧ ∃ b, confidentialMessageSentAt tr input.fst input.snd.fst b input.snd.snd
  step input := ⟨ _, receiveConfidential input.fst input.snd.fst input.snd.snd ⟩

def sendConfidentialAttacker.reachability: ReachabilityConfig where
  Input := Participant × Participant × Bytes
  PreCond input tr := input.snd.snd.AttackerKnows tr
  step input := ⟨ _, sendConfidentialAttacker input.fst input.snd.fst input.snd.snd ⟩


def receiveConfidentialAttacker.reachability: ReachabilityConfig := .make (fun (sender, receiver, handle, comp_handle) => receiveConfidentialAttacker sender receiver handle comp_handle)
def compromiseParticipant.reachability: ReachabilityConfig := .make compromiseParticipant

-- analogous to LongTermKeys
def reachability.internal (i:Fin 3) : ReachabilityConfig := match i with
  | 0 => compromiseParticipant.reachability
  | 1 => receiveConfidentialAttacker.reachability
  | 2 => sendConfidentialAttacker.reachability

def reachability : ReachabilityConfig :=
  .combine reachability.internal

-- required in order to use the individual configs directly
public instance: ReachabilityConfig.HasStep compromiseParticipant.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 0) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep receiveConfidentialAttacker.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 1) (.combine (reachability.internal))
public instance: ReachabilityConfig.HasStep sendConfidentialAttacker.reachability reachability := inferInstanceAs <| ReachabilityConfig.HasStep (reachability.internal 2) (.combine (reachability.internal))

end


section

-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipant
public
theorem compromiseParticipant.preservesReachability
  [ExecTraceTypes]
  [ExecTraceTypes.Has ExecEntryT] [ExecTraceTypes.Has Compromise.ExecEntryT] [ExecTraceTypes.Has AttackerLearns.ExecEntryT]
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has compromiseParticipant.reachability config]
  (participant : Participant)
  : (compromiseParticipant participant).PreservesReachability config (fun _x => True) (fun i tr => participantCompromisedAt tr participant i) := by
  intro tr h_reach h_pre
  dsimp only[participantCompromisedAt]
  constructor
  . have := Traceful.PreservesReachability_base compromiseParticipant.reachability config participant tr h_reach (by trivial)
    exact this.1
  . simp only [compromiseParticipant, appendEntry, Traceful.run_mk, Traceful.run_bind, Traceful.run_pure]
    grind [Trace.append, Trace.at?, Trace.at, Trace.length, TraceEntryHas.inj_proj_eq]

public
theorem sendConfidential.preservesReachability
  [ExecTraceTypes]
  [ExecTraceTypes.Has ExecEntryT] [ ExecTraceTypes.Has Compromise.ExecEntryT]
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has sendConfidential.reachability config]
  (sender receiver : Participant) (bytes : Bytes)
  : (sendConfidential sender receiver bytes).PreservesReachability config (fun _tr => True) (fun i tr => confidentialMessageSentAt tr sender receiver bytes i) := by
  intro tr h_reach h_pre
  dsimp only[confidentialMessageSentAt]
  constructor
  . have := Traceful.PreservesReachability_base sendConfidential.reachability config (sender, receiver, bytes) tr h_reach (by trivial)
    exact this.1
  . simp only [sendConfidential, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append]

theorem sendConfidentialAttacker.preservesReachability
  [ExecTraceTypes]
  [ExecTraceTypes.Has ExecEntryT] [ ExecTraceTypes.Has Compromise.ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  (config : ReachabilityConfig)
  [ReachabilityConfig.Has sendConfidentialAttacker.reachability config]
  (sender receiver : Participant) (bytes : Bytes)
  : (sendConfidentialAttacker sender receiver bytes).PreservesReachability config (fun tr => bytes.AttackerKnows tr) (fun i tr => confidentialMessageSentAt tr sender receiver bytes i) := by
  intro tr h_reach h_pre
  dsimp only[confidentialMessageSentAt]
  constructor
  . have := Traceful.PreservesReachability_base sendConfidentialAttacker.reachability config (sender, receiver, bytes) tr h_reach (by trivial)
    exact this.1
  . simp only [sendConfidentialAttacker, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append]

public
theorem receiveConfidential.preservesReachability
  [ExecTraceTypes]
  [ExecTraceTypes.Has ExecEntryT] [ ExecTraceTypes.Has Compromise.ExecEntryT]
  (config : ReachabilityConfig)
  (sender receiver : Participant) (handle : Nat)
  : (receiveConfidential sender receiver handle).PreservesReachability config
      (fun tr => participantCompromised tr receiver ∧ (∃ bytes, confidentialMessageSentAt tr sender receiver bytes handle))
      (fun bytes tr => confidentialMessageSentAt tr sender receiver bytes handle) := by
  dsimp only [receiveConfidential, Traceful.PreservesReachability]
  dsimp only[confidentialMessageSentAt]
  intro tr h_reach h_pre

  apply Traceful.PreservesReachabilityFrom_bind
  . apply getEntryExtended.preservesReachability config handle
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  -- preserve reachability from guard
  apply Traceful.PreservesReachabilityFrom_bind
  . apply guard_preservesReachability
  . assumption
  . grind
  intro _ tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom_pure
  . assumption
  . grind[Trace.at?_le]
  done

public
theorem receiveConfidentialAttacker.preservesReachability
  [ExecTraceTypes]
  [ExecTraceTypes.Has ExecEntryT] [ ExecTraceTypes.Has Compromise.ExecEntryT]
  (config : ReachabilityConfig)
  (sender receiver : Participant) (handle comp_handle : Nat)
  : (receiveConfidentialAttacker sender receiver handle comp_handle).PreservesReachability config
      (fun tr => participantCompromised tr receiver ∧ (∃ bytes, confidentialMessageSentAt tr sender receiver bytes handle))
      (fun bytes tr => confidentialMessageSentAt tr sender receiver bytes handle) := by
  dsimp only [receiveConfidentialAttacker, Traceful.PreservesReachability]
  dsimp only[confidentialMessageSentAt]
  intro tr h_reach h_pre

  apply Traceful.PreservesReachabilityFrom_bind
  . apply getEntryExtended.preservesReachability
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  -- preserve reachability from guard
  apply Traceful.PreservesReachabilityFrom_bind
  . apply guard_preservesReachability
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom_bind
  . apply getEntryExtended.preservesReachability
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  -- preserve reachability from guard
  apply Traceful.PreservesReachabilityFrom_bind
  . apply guard_preservesReachability
  . assumption
  . grind
  intro _ tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom_pure
  . assumption
  . grind[Trace.at?_le]
  done

end



variable
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [BytesInvariants] [BytesInvariantsProofs]
  [CommunicationInvariants]
  [ExecTraceTypes.Has ExecEntryT]
  [ExecTraceTypes.Has Compromise.ExecEntryT]
  [ExecTraceTypes.Has AttackerLearns.ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [ProofTraceTypes.Has Compromise.ProofEntryT]
  [ProofTraceTypes.Has AttackerLearns.ExecEntryT]
  [TraceInvariant.Has ProofEntryT]
  [TraceInvariant.Has Compromise.ProofEntryT]
  [TraceInvariant.Has AttackerLearns.ExecEntryT]
  [BaseAttackerKnowledge] [AttackerKnowledge]
  [BaseAttackerKnowledgeTheorem] [AttackerKnowledgeTheorem]

public instance: ReachableImpliesInvariant compromiseParticipant.reachability where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipant.proof participant).pf
    unfold hoareTriple at *
    unfold compromiseParticipant.reachability
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: ReachableImpliesInvariant receiveConfidentialAttacker.reachability where
  pf input := by
    have ⟨ sender, receiver, handle, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (receiveConfidentialAttacker.proof sender receiver handle comp_handle).pf
    unfold hoareTriple at *
    unfold receiveConfidentialAttacker.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.AttackerKnows_implies_Publishable]

public instance: ReachableImpliesInvariant sendConfidentialAttacker.reachability where
  pf input := by
    have ⟨ sender, receiver, payload ⟩ := input
    apply HoareTriple.mk
    let pf := (sendConfidentialAttacker.proof sender receiver payload).pf
    unfold hoareTriple at *
    unfold sendConfidentialAttacker.reachability
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.AttackerKnows_implies_Publishable]

public instance: ∀ i, ReachableImpliesInvariant (reachability.internal i)
  | 0 => inferInstanceAs <| ReachableImpliesInvariant compromiseParticipant.reachability
  | 1 => inferInstanceAs <| ReachableImpliesInvariant receiveConfidentialAttacker.reachability
  | 2 => inferInstanceAs <| ReachableImpliesInvariant sendConfidentialAttacker.reachability

public instance: ReachableImpliesInvariant (reachability) := inferInstanceAs (ReachableImpliesInvariant (.combine reachability.internal))

end Reachability

end DY.Communication.Confidential
