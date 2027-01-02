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
public import DyleanExtensions.Actions.ProtocolEvent

namespace DY.Communication.Confidential

variable [Bytes.Def]

section Execution

public
structure TracePart.Exec where
  payload : Bytes
  sender : Participant
  receiver : Participant
  deriving DecidableEq

public
instance [Repr Bytes] : Repr TracePart.Exec where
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
abbrev TracePart.Exec := CommunicationCompromiseEvent

end Compromise


namespace AttackerLearns

public
structure TracePart.Exec where
  compromise_handle: Nat
  deriving DecidableEq

public
instance : Repr TracePart.Exec where
  reprPrec e _ := "compromised: " ++ (repr e.compromise_handle)

end AttackerLearns





variable
  [ExecTrace.Def] [ExecTrace has% Compromise]

-- alternative: iterate through trace and put all messages sent to this participant publicly onto Network.
public
def compromiseParticipant
  [ExecTrace has% AttackerLearns]
  (participant : Participant): Traceful Nat := do
  let r ← appendEntry (Compromise.CommunicationCompromiseEvent.mk participant)
  let _ ← appendEntry ({compromise_handle:=r} : AttackerLearns.TracePart.Exec)
  return r

@[expose]
public
def participantCompromisedAt
  (tr : ExecTrace) (participant : Participant) (i : Nat) : Prop
    := tr.at? i = some (Compromise.CommunicationCompromiseEvent.mk participant) -- ∧ tr.at? i.succ = some (AttackerLearns.TracePart.Exec.mk i)

@[expose]
public
def participantCompromised
  (tr : ExecTrace) (participant : Participant) : Prop
    := ∃i, participantCompromisedAt tr participant i

omit [Bytes.Def]
@[grind .]
public
theorem participantCompromisedAt_implies_participantCompromised
  (tr : ExecTrace) (participant : Participant) (i : Nat) :
    participantCompromisedAt tr participant i → participantCompromised tr participant
  := by
    grind[participantCompromised]

@[grind_mono→]
public
theorem participantCompromisedAt.mono
    (tr1 tr2 : ExecTrace) (participant : Participant) (i : Nat)
  : tr1 ≤ tr2
    → participantCompromisedAt tr1 participant i → participantCompromisedAt tr2 participant i
  := by
    unfold participantCompromisedAt
    grind

@[grind_mono→]
public
theorem participantCompromised.mono
  (tr1 tr2 : ExecTrace) (participant : Participant) :
    tr1 ≤ tr2 → participantCompromised tr1 participant → participantCompromised tr2 participant
    := by unfold participantCompromised participantCompromisedAt; grind




end compromise


variable [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]

public
def sendConfidentialAttacker (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: TracePart.Exec)
  appendEntry entry

public
def receiveConfidentialAttacker [ExecTrace has% Compromise] (_sender receiver : Participant) (handle: Nat) (comp_handle: Nat): Traceful Bytes := do
  let comp_entry: Compromise.TracePart.Exec ← getEntryExtended comp_handle
  guard (comp_entry.participant = receiver)
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.receiver = receiver)
  return entry.payload

public
def sendConfidential (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: TracePart.Exec)
  appendEntry entry

public
def receiveConfidential (_sender receiver : Participant) (handle: Nat): Traceful Bytes := do
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.receiver = receiver)
  return entry.payload

-- definitions like MessageSentAt from Network.lean
@[expose]
public
def confidentialMessageSentAt (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat) :=
  tr.at? i = some (TracePart.Exec.mk bytes sender receiver)

@[expose, simp]
public
def confidentialMessageSent (tr : ExecTrace) (sender receiver : Participant) (bytes : Bytes) :=
  exists i, confidentialMessageSentAt tr sender receiver bytes i


@[grind_mono→]
public
theorem confidentialMessageSent.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → confidentialMessageSentAt tr1 sender receiver bytes i
    → confidentialMessageSentAt tr2 sender receiver bytes i
  := by
    unfold confidentialMessageSentAt
    grind[Trace.at?.mono]

@[grind_mono→]
public
theorem confidentialMessageSent.mono' (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes) (i : Nat)
  : tr1 ≤ tr2
    → confidentialMessageSentAt tr2 sender receiver bytes i
    → i < tr1.length
    → confidentialMessageSentAt tr1 sender receiver bytes i
  := by
      unfold confidentialMessageSentAt
      grind[Trace.at?_eq_some_iff]

@[grind_mono→]
public
theorem confidentialMessage.mono (tr1 tr2 : ExecTrace) (sender receiver : Participant) (bytes : Bytes)
  : tr1 ≤ tr2
    → confidentialMessageSent tr1 sender receiver bytes
    → confidentialMessageSent tr2 sender receiver bytes
  := by
    unfold confidentialMessageSent
    have := confidentialMessageSent.mono tr1 tr2 sender receiver bytes
    grind[confidentialMessageSent.mono]

variable [ExecTrace has% Compromise]
omit [Bytes.Def]










end Execution

section Proof

public
abbrev TracePart.Proof := TracePart.Exec

public
instance: ProofTrace.Part TracePart.Exec TracePart.Proof := ProofTrace.Part.default TracePart.Exec

public
instance: ExecEntryAssociatedWithProofEntry TracePart.Exec TracePart.Proof where


public
class CommunicationInvariants [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] where
  confidential : ProofTrace → Participant → Participant → Bytes → Prop

  confidential_mono : ∀ tr1 tr2 sender receiver payload,
    tr1 ≤ tr2 → confidential tr1 sender receiver payload →
    confidential tr2 sender receiver payload

grind_pattern [grind_mono] CommunicationInvariants.confidential_mono =>
tr1 ≤ tr2, CommunicationInvariants.confidential tr1 sender receiver payload


-- Label to represent compromising a participants communication.
-- If this label is corrupt, all messages sent to this participant
-- can be read.
public
def CommunicationLabel
  [ExecTrace.Def]
  [ExecTrace has% Compromise]
  -- [ExecTrace has% AttackerLearns]
  (participant : Participant) : Label := {
  IsCorrupt tr := participantCompromised tr participant
  isCorrupt_mono tr1 tr2 := participantCompromised.mono tr1 tr2 participant
}

-- entry invariant
public
instance
  [ExecTrace.Def] [ExecTrace has% Compromise]
  [ExecTrace has% AttackerLearns]
  [ProofTrace.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]
  : Trace.Invariant.Part TracePart.Proof
where
  Invariant tr entry :=
      -- TODO: allow transfer of publishable messages. Then invariant does not hold.
      -- this has to be handled here in order for attacker send function to work.
      entry.payload.Publishable tr
    ∨ (entry.payload.KnowableBy (CommunicationLabel entry.receiver) tr
    ∧ (CommunicationInvariants.confidential tr entry.sender entry.receiver entry.payload))



namespace Compromise

public
abbrev TracePart.Proof := TracePart.Exec

public
instance: ProofTrace.Part TracePart.Exec TracePart.Proof := ProofTrace.Part.default TracePart.Exec

public
instance: ExecEntryAssociatedWithProofEntry TracePart.Exec TracePart.Proof where

public
instance
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Def]
  : Trace.Invariant.Part TracePart.Proof
where
  Invariant _tr _entry :=
      -- TODO: allow transfer of publishable messages. Then invariant does not hold.
      -- this has to be handled here in order for attacker send function to work.
      True

end Compromise

namespace AttackerLearns

public
abbrev TracePart.Proof := TracePart.Exec

public
instance: ProofTrace.Part TracePart.Exec TracePart.Proof := ProofTrace.Part.default TracePart.Exec

public
instance: ExecEntryAssociatedWithProofEntry TracePart.Exec TracePart.Proof where

public
instance
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ExecTrace has% Compromise]
  [ProofTrace.Def]  [ProofTrace.Has Compromise.TracePart.Proof]
  : Trace.Invariant.Part TracePart.Proof
where
  Invariant tr entry :=
      -- compromise was added previously
      ∃ (comp: Compromise.TracePart.Exec), tr.at? entry.compromise_handle = some comp

end AttackerLearns







section AttackerKnows

-- compromise before message
public
def TracePart.baseAttackerKnows
  [ExecTrace.Def] [ExecTrace has% Compromise] [ExecTrace has% AttackerLearns]
: Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows tr entry msg := entry.payload = msg ∧ (participantCompromised tr entry.receiver)

public
def Compromise.TracePart.baseAttackerKnows
  [ExecTrace.Def]
  [ExecTrace has% Confidential]
  [ExecTrace has% Compromise]
: Trace.BaseAttackerKnows.Part Compromise.TracePart.Exec where
  AttackerKnows _tr _entry _msg := False -- ∃ sender, confidentialMessageSent tr sender entry.participant msg

-- message before compromise
public
def AttackerLearns.TracePart.baseAttackerKnows
  [ExecTrace.Def] [ExecTrace has% Confidential] [ExecTrace has% Compromise] [ExecTrace has% AttackerLearns]
  : Trace.BaseAttackerKnows.Part TracePart.Exec where
  AttackerKnows tr entry msg :=
  ∃ (comp_entry : Compromise.TracePart.Exec),
    (tr.at? entry.compromise_handle : Option Compromise.TracePart.Exec) = some comp_entry ∧
    ∃ sender, confidentialMessageSent tr sender comp_entry.participant msg

variable
    [ExecTrace.Def]
    [ExecTrace.Has TracePart.Exec]
    [ExecTrace has% Compromise]
    [ExecTrace has% AttackerLearns]
    [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
    [Trace.BaseAttackerKnows.Has TracePart.baseAttackerKnows]
    [Trace.BaseAttackerKnows has% Compromise]
    [Trace.BaseAttackerKnows has% AttackerLearns]


-- if attacker learns bytes from entry,
-- then the bytes must be publishable
public
instance baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace has% Compromise]
  [Trace.Invariant has% Compromise]
  [ExecTrace has% AttackerLearns]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.BaseAttackerKnows.Def]:
  Trace.publishable_of_baseAttackerKnows.Part TracePart.Proof TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro invBefore AttackerKnows
    dsimp only[Trace.Invariant.Part.Invariant] at invBefore
    simp[TracePart.baseAttackerKnows, ProofTrace.Part.erase] at AttackerKnows
    let ⟨ b_eq_entry, comp ⟩ := AttackerKnows
    suffices b.Publishable trBefore by
      simp[Bytes.Publishable]
      constructor
      . have := Bytes.Invariant.mono_fast b trBefore (trBefore.append entry) (by grind[Trace.le_append]) (by grind)
        grind
      grind[Trace.erase_append, Trace.le_append]
    unfold Bytes.Publishable
    constructor
    . grind
    . unfold Label.CanFlow
      intro tr h_le _
      subst b
      simp at AttackerKnows
      have : (CommunicationLabel entry.receiver).IsCorrupt tr := by
        grind[CommunicationLabel, participantCompromised.mono]
      obtain pub | invBefore := invBefore
      . grind
      . have : (entry.payload.label trBefore).CanFlow (CommunicationLabel entry.receiver) tr := by grind
        grind[Label.CanFlow]
      done

public
instance Compromise.baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Invariants.Def]
  [ExecTrace has% Confidential]
  [ProofTrace has% Confidential]
  [Trace.Invariant.Part   Confidential.TracePart.Proof]
  [Trace.Invariant.Has  Confidential.TracePart.Proof]
  [ExecTrace has%  Compromise]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has  Compromise.TracePart.Proof]
  [CommunicationInvariants]
  : Trace.publishable_of_baseAttackerKnows.Part Compromise.TracePart.Proof Compromise.TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro invBefore AttackerKnows
    simp [Trace.Invariant.Part.Invariant] at invBefore
    simp [TracePart.baseAttackerKnows, ProofTrace.Part.erase] at AttackerKnows
    done

public
instance AttackerLearns.baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def]
  [Bytes.Invariants.Lawful]
  [ExecTrace has%  Confidential]
  [ProofTrace.Has Confidential.TracePart.Proof]
  [Trace.Invariant.Part   Confidential.TracePart.Proof]
  [Trace.Invariant.Has  Confidential.TracePart.Proof]
  [ExecTrace has%  Compromise]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has  Compromise.TracePart.Proof]
  [ExecTrace has%  AttackerLearns]
  [ProofTrace.Has AttackerLearns.TracePart.Proof]
  [Trace.Invariant.Has  AttackerLearns.TracePart.Proof]
  [CommunicationInvariants]
  : Trace.publishable_of_baseAttackerKnows.Part AttackerLearns.TracePart.Proof AttackerLearns.TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro invBefore AttackerKnows

    -- TODO: make reusable
    suffices b.Publishable trBefore by
      simp[Bytes.Publishable]
      constructor
      . have := Bytes.Invariant.mono_fast b trBefore (trBefore.append entry) (by grind[Trace.le_append]) (by grind)
        grind
      grind[Trace.erase_append, Trace.le_append]

    simp [Trace.Invariant.Part.Invariant] at invBefore
    simp [AttackerLearns.TracePart.baseAttackerKnows, ProofTrace.Part.erase] at AttackerKnows
    let ⟨ comp_entry, comp_entry_at, sender, send_handle, sent ⟩ := AttackerKnows
    let send_entry : Confidential.TracePart.Exec := { payload := b, sender := sender, receiver := comp_entry.participant }

    unfold Bytes.Publishable
    constructor
    . -- get this from trace invariant of other entries?
      sorry
    . unfold Label.CanFlow
      intro tr h_le _
      have : (CommunicationLabel comp_entry.participant).IsCorrupt tr := by
        simp[CommunicationLabel, participantCompromised, participantCompromisedAt]
        refine ⟨entry.compromise_handle, ?_⟩
        have := Trace.at?.mono (EntryT:=Compromise.TracePart.Exec) trBefore.erase tr entry.compromise_handle (by grind)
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
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [ExecTrace has% Compromise]
  [ExecTrace has% AttackerLearns]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Has AttackerLearns.TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has AttackerLearns.TracePart.Proof]
  (participant: Participant)
  : HoareTriple (compromiseParticipant participant) (fun _ => True) (fun c tr => participantCompromisedAt tr.erase participant c)
:= by
  unfold compromiseParticipant
  let entry : Compromise.TracePart.Proof := {participant}
  step with ⟨ fun _ => entry ⟩ by
    simp[Trace.Invariant.Part.Invariant, ProofTrace.Part.erase]
    grind

  let learns : AttackerLearns.TracePart.Proof := {compromise_handle:=r}
  step with ⟨fun _ => learns⟩ by
    simp[Trace.Invariant.Part.Invariant, ProofTrace.Part.erase]
    grind

  step

  -- TODO: make reusable?
  have h_at?_r : tr.at? r = some entry := by assumption
  have : tr.erase.at? r = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_r
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  simp[participantCompromisedAt]
  grind




theorem entry_at_implies_erase_entry_at
  [ExecTrace.Def] [ProofTrace.Def] [ExecTrace.Has TracePart.Proof] [ProofTrace.Has TracePart.Proof]
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Proof)
  (h_at?_x : tr.at? x = some entry)
  : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind

variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% AttackerLearns]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]

-- QUESTION: warning seems to be false positive, step fails if Bytes.Invariants.Lawful missing
@[instance]
public
theorem sendConfidential.proof
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendConfidential sender receiver msg)
    (fun tr => msg.Invariant tr
      -- has to be ensured by higher layer, mainly concerning message label
      ∧ (msg.label tr).CanFlow (CommunicationLabel receiver) tr.erase
      ∧ CommunicationInvariants.confidential tr sender receiver msg)
    (fun i tr => confidentialMessageSentAt tr.erase sender receiver msg i)
  := by
    apply HoareTriple.mk
    unfold sendConfidential
    dsimp only
    -- appendEntry
    let entry : TracePart.Proof := {sender, receiver, payload:=msg}
    step with ⟨ fun _ => entry ⟩ by
      simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]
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
  have h_entry : ∃ proofEntry:TracePart.Proof,
      entry = ProofTrace.Part.erase proofEntry ∧
      Trace.Invariant.Part.Invariant (tr.prefix handle) proofEntry ∧
      tr.at? handle = some proofEntry := by grind
  obtain ⟨ proof_entry, h_entry ⟩ := h_entry
  have : proof_entry = entry := by
    simp[ProofTrace.Part.erase] at h_entry
    grind
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  clear h_entry
  -- guard
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : Trace.Invariant.Part.Invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    grind[Trace.at?_eq_some_iff, Trace.invariant_at, Trace.Invariant.Has.invariant_commutes]
  simp[Trace.Invariant.Part.Invariant] at entry_inv
  obtain ⟨ pub, entry_inv ⟩ := entry_inv
  . grind
  . right
    refine ⟨ ?_, entry.sender, ?_ ⟩
    . grind
    . grind[CommunicationInvariants.confidential_mono]


variable
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof] in

@[instance]
public
theorem receiveConfidentialAttacker.proof
  [ExecEntryAssociatedWithProofEntry Compromise.TracePart.Exec Compromise.TracePart.Proof]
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
  obtain ⟨ proof_entry, h_entry ⟩ : ∃ proofEntry:Compromise.TracePart.Proof,
      comp_entry = ProofTrace.Part.erase proofEntry ∧
      tr.at? comp_handle = some proofEntry := by grind
  have : proof_entry = comp_entry := by
    simp[ProofTrace.Part.erase] at h_entry
    grind
  rename_i p; clear p
  have : tr.at? comp_handle = some proof_entry := by grind
  clear h_entry
  -- guard
  step
  -- getEntry
  step
  -- postcondition of getEntry
  obtain ⟨ proof_entry, h_entry ⟩ : ∃ proofEntry:TracePart.Proof,
      entry = ProofTrace.Part.erase proofEntry ∧
      tr.at? handle = some proofEntry := by grind
  have : proof_entry = entry := by
    simp[ProofTrace.Part.erase] at h_entry
    grind
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  clear h_entry
  -- guard
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : Trace.Invariant.Part.Invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    grind[Trace.at?_eq_some_iff, Trace.invariant_at, Trace.Invariant.Has.invariant_commutes]
  simp[Trace.Invariant.Part.Invariant] at entry_inv
  obtain ⟨ pub, entry_inv ⟩ := entry_inv
  . grind
  . right
    refine ⟨ ?_, entry.sender, ?_ ⟩
    . grind
    . grind[CommunicationInvariants.confidential_mono]



-- False positive: cannot omit as step would fail
-- omit [Bytes.Invariants.Lawful]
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
  let entry : TracePart.Proof := {sender, receiver, payload:=msg}
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]
    grind
  unfold confidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  grind[entry_at_implies_erase_entry_at]

end Proof


section Reachability





@[expose]
public section

variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]   [ExecTrace.Has Compromise.TracePart.Exec]   [ExecTrace has% AttackerLearns]
  [ProofTrace.Has TracePart.Proof] [ProofTrace.Has Compromise.TracePart.Proof] [ProofTrace.Has AttackerLearns.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]  [Trace.Invariant.Has Compromise.TracePart.Proof]  [Trace.Invariant.Has AttackerLearns.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

-- not added to global transition system
def sendConfidential.transitionSystem: TransitionSystem where
  Input := Participant × Participant × Bytes
  PreCond _input _tr := True
  step input := ⟨ _, sendConfidential input.fst input.snd.fst input.snd.snd ⟩

-- not added to global transition system
def receiveConfidential.transitionSystem: TransitionSystem where
  Input := Participant × Participant × Nat
  PreCond input tr := participantCompromised tr input.snd.fst ∧ ∃ b, confidentialMessageSentAt tr input.fst input.snd.fst b input.snd.snd
  step input := ⟨ _, receiveConfidential input.fst input.snd.fst input.snd.snd ⟩

def sendConfidentialAttacker.transitionSystem: TransitionSystem where
  Input := Participant × Participant × Bytes
  PreCond input tr := input.snd.snd.AttackerKnows tr
  step input := ⟨ _, sendConfidentialAttacker input.fst input.snd.fst input.snd.snd ⟩


def receiveConfidentialAttacker.transitionSystem: TransitionSystem := .make (fun (sender, receiver, handle, comp_handle) => receiveConfidentialAttacker sender receiver handle comp_handle)
def compromiseParticipant.transitionSystem: TransitionSystem := .make compromiseParticipant

-- analogous to LongTermKeys
def transitionSystem.internal (i:Fin 3) : TransitionSystem := match i with
  | 0 => compromiseParticipant.transitionSystem
  | 1 => receiveConfidentialAttacker.transitionSystem
  | 2 => sendConfidentialAttacker.transitionSystem

def transitionSystem : TransitionSystem :=
  .combine transitionSystem.internal

-- required in order to use the individual configs directly
public instance: TransitionSystem.HasStep compromiseParticipant.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 0) (.combine (transitionSystem.internal))
public instance: TransitionSystem.HasStep receiveConfidentialAttacker.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 1) (.combine (transitionSystem.internal))
public instance: TransitionSystem.HasStep sendConfidentialAttacker.transitionSystem transitionSystem := inferInstanceAs <| TransitionSystem.HasStep (transitionSystem.internal 2) (.combine (transitionSystem.internal))

end


section

-- compromisedProtocolRun_preservesReachability needs postcondition of compromiseParticipant
public
theorem compromiseParticipant.preservesReachability
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec] [ExecTrace has% Compromise] [ExecTrace has% AttackerLearns]
  (config : TransitionSystem)
  [TransitionSystem.Has compromiseParticipant.transitionSystem config]
  (participant : Participant)
  : (compromiseParticipant participant).PreservesReachability config (fun _x => True) (fun i tr => participantCompromisedAt tr participant i) := by
  intro tr h_reach h_pre
  dsimp only[participantCompromisedAt]
  constructor
  . have := TransitionSystem.preservesReachability_step compromiseParticipant.transitionSystem config participant tr h_reach (by trivial)
    exact this.1
  . simp only [compromiseParticipant, appendEntry, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
    grind[Trace.at?_append_append_length, Trace.at?_append_length]

public
theorem sendConfidential.preservesReachability
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec] [ ExecTrace has% Compromise]
  (config : TransitionSystem)
  [TransitionSystem.Has sendConfidential.transitionSystem config]
  (sender receiver : Participant) (bytes : Bytes)
  : (sendConfidential sender receiver bytes).PreservesReachability config (fun _tr => True) (fun i tr => confidentialMessageSentAt tr sender receiver bytes i) := by
  intro tr h_reach h_pre
  dsimp only[confidentialMessageSentAt]
  constructor
  . have := TransitionSystem.preservesReachability_step sendConfidential.transitionSystem config (sender, receiver, bytes) tr h_reach (by trivial)
    exact this.1
  . simp only [sendConfidential, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append_length]

theorem sendConfidentialAttacker.preservesReachability
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec] [ ExecTrace has% Compromise]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (config : TransitionSystem)
  [TransitionSystem.Has sendConfidentialAttacker.transitionSystem config]
  (sender receiver : Participant) (bytes : Bytes)
  : (sendConfidentialAttacker sender receiver bytes).PreservesReachability config (fun tr => bytes.AttackerKnows tr) (fun i tr => confidentialMessageSentAt tr sender receiver bytes i) := by
  intro tr h_reach h_pre
  dsimp only[confidentialMessageSentAt]
  constructor
  . have := TransitionSystem.preservesReachability_step sendConfidentialAttacker.transitionSystem config (sender, receiver, bytes) tr h_reach (by trivial)
    exact this.1
  . simp only [sendConfidentialAttacker, appendEntry, Traceful.run_mk]
    grind[Trace.at?_append_length]

public
theorem receiveConfidential.preservesReachability
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec] [ ExecTrace has% Compromise]
  (config : TransitionSystem)
  (sender receiver : Participant) (handle : Nat)
  : (receiveConfidential sender receiver handle).PreservesReachability config
      (fun tr => participantCompromised tr receiver ∧ (∃ bytes, confidentialMessageSentAt tr sender receiver bytes handle))
      (fun bytes tr => confidentialMessageSentAt tr sender receiver bytes handle) := by
  dsimp only [receiveConfidential, Traceful.PreservesReachability]
  dsimp only[confidentialMessageSentAt]
  intro tr h_reach h_pre

  apply Traceful.PreservesReachabilityFrom.bind
  . apply getEntryExtended.preservesReachability config handle
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  -- preserve transitionSystem from guard
  apply Traceful.PreservesReachabilityFrom.bind
  . apply guard_preservesReachability
  . assumption
  . grind
  intro _ tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom.pure
  . assumption
  . grind[Trace.at?.mono]
  done

public
theorem receiveConfidentialAttacker.preservesReachability
  [ExecTrace.Def]
  [ExecTrace.Has TracePart.Exec] [ ExecTrace has% Compromise]
  (config : TransitionSystem)
  (sender receiver : Participant) (handle comp_handle : Nat)
  : (receiveConfidentialAttacker sender receiver handle comp_handle).PreservesReachability config
      (fun tr => participantCompromised tr receiver ∧ (∃ bytes, confidentialMessageSentAt tr sender receiver bytes handle))
      (fun bytes tr => confidentialMessageSentAt tr sender receiver bytes handle) := by
  dsimp only [receiveConfidentialAttacker, Traceful.PreservesReachability]
  dsimp only[confidentialMessageSentAt]
  intro tr h_reach h_pre

  apply Traceful.PreservesReachabilityFrom.bind
  . apply getEntryExtended.preservesReachability
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  -- preserve transitionSystem from guard
  apply Traceful.PreservesReachabilityFrom.bind
  . apply guard_preservesReachability
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom.bind
  . apply getEntryExtended.preservesReachability
  . assumption
  . trivial
  intro entry tr h_post h_reach h_le

  -- preserve transitionSystem from guard
  apply Traceful.PreservesReachabilityFrom.bind
  . apply guard_preservesReachability
  . assumption
  . grind
  intro _ tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom.pure
  . assumption
  . grind[Trace.at?.mono]
  done

end



variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% AttackerLearns]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Has AttackerLearns.TracePart.Exec]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has AttackerLearns.TracePart.Exec]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  [Trace.publishable_of_baseAttackerKnows.Proof] [Bytes.publishable_of_attackerKnows.Proof]

public instance: Trace.invariant_of_reachable.Part compromiseParticipant.transitionSystem where
  pf input := by
    let participant := input
    apply HoareTriple.mk
    let pf := (compromiseParticipant.proof participant).pf
    unfold Triple at *
    unfold compromiseParticipant.transitionSystem
    simp
    simp at pf
    intro tr h_inv
    let ⟨ trp, pf ⟩ := pf tr h_inv
    refine ⟨ trp, ?_ ⟩
    grind

public instance: Trace.invariant_of_reachable.Part receiveConfidentialAttacker.transitionSystem where
  pf input := by
    have ⟨ sender, receiver, handle, comp_handle ⟩ := input
    apply HoareTriple.mk
    let pf := (receiveConfidentialAttacker.proof sender receiver handle comp_handle).pf
    unfold Triple at *
    unfold receiveConfidentialAttacker.transitionSystem
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.publishable_of_attackerKnows]

public instance: Trace.invariant_of_reachable.Part sendConfidentialAttacker.transitionSystem where
  pf input := by
    have ⟨ sender, receiver, payload ⟩ := input
    apply HoareTriple.mk
    let pf := (sendConfidentialAttacker.proof sender receiver payload).pf
    unfold Triple at *
    unfold sendConfidentialAttacker.transitionSystem
    simp
    simp at pf
    simp[wp]
    simp[wp] at pf
    grind[Bytes.publishable_of_attackerKnows]

public instance: ∀ i, Trace.invariant_of_reachable.Part (transitionSystem.internal i)
  | 0 => inferInstanceAs <| Trace.invariant_of_reachable.Part compromiseParticipant.transitionSystem
  | 1 => inferInstanceAs <| Trace.invariant_of_reachable.Part receiveConfidentialAttacker.transitionSystem
  | 2 => inferInstanceAs <| Trace.invariant_of_reachable.Part sendConfidentialAttacker.transitionSystem

public instance: Trace.invariant_of_reachable.Part (transitionSystem) := inferInstanceAs (Trace.invariant_of_reachable.Part (.combine transitionSystem.internal))

end Reachability

end DY.Communication.Confidential
