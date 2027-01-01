module

public import Library.Communication.AuthenticatedConfidential.Core
import all Library.Communication.AuthenticatedConfidential.Core
public import Library.Communication.AuthenticatedConfidential.Labels
import all Library.Communication.AuthenticatedConfidential.Labels
public import Library.Communication.AuthenticatedConfidential.Invariants
import all Library.Communication.AuthenticatedConfidential.Invariants
public import Library.Communication.AuthenticatedConfidential.Api
import all Library.Communication.AuthenticatedConfidential.Api

public import DyleanExtensions.Bytes.Invariants

public meta import DY.Meta.Step.Init

namespace DY.Communication.AuthenticatedConfidential


variable [Bytes.Def]



public section Proof


-- if attacker learns bytes from entry,
-- then the bytes must be publishable
instance baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace has% Compromise]
  [ProofTrace has% Compromise]
  [Trace.Invariant has% Compromise]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.BaseAttackerKnows.Def]:
  Trace.publishable_of_baseAttackerKnows.Part TracePart.Proof TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro invBefore AttackerKnows
    simp [Trace.Invariant.Part.Invariant] at invBefore
    simp [TracePart.baseAttackerKnows, ProofTrace.Part.erase] at AttackerKnows
    let ⟨ b_eq_entry, comp ⟩ := AttackerKnows
    unfold Bytes.Publishable
    constructor
    . grind
    . unfold Label.CanFlow
      intro tr h_le _
      subst b
      simp at AttackerKnows
      have : (ConfidentialCommunicationLabel entry.receiver trBefore.length).IsCorrupt tr := by
        simp[ConfidentialCommunicationLabel]
        grind[messageConfidentialityCompromised.mono]
      obtain honest | from_attacker := invBefore
      . grind
      . have : (entry.payload.label trBefore).CanFlow (ConfidentialCommunicationLabel entry.receiver trBefore.length) tr := by grind
        grind[Label.CanFlow]
      done

instance Compromise.baseAttackerKnowledgeTheorem
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def] [Bytes.Invariants.Def]
  [CommunicationInvariants]
  [ExecTrace has% Compromise]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [ExecTrace.Has TracePart.Exec]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]:
  Trace.publishable_of_baseAttackerKnows.Part Compromise.TracePart.Proof Compromise.TracePart.baseAttackerKnows
where
  pf trBefore entry b := by
    intro inv knows
    trivial


@[instance]
theorem compromiseParticipantAuthentication.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  (participant: Participant)
  : HoareTriple (compromiseParticipantAuthentication participant) (fun _ => True) (fun _ tr => participantAuthenticationCompromised tr.erase participant )
:= by
  unfold compromiseParticipantAuthentication
  let entry := Compromise.Event.Authentication participant
  step with ⟨ fun _ => entry ⟩ by
    simp[Trace.Invariant.Part.Invariant, ProofTrace.Part.erase]
    trivial
  unfold participantAuthenticationCompromised participantAuthenticationCompromisedAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_at_erase?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  grind








@[grind]
def publishCompromisedMessages.loopInv
  [ExecTrace.Def] [ProofTrace.Def]
  [ExecTrace has% Compromise]
  (_comp_handle: Nat)
  (numbers: List Nat)
  : numbers.Cursor × PUnit → ProofTrace → Prop
:=
  fun (_, _elements) _tr =>
      True

omit [Bytes.Def] in
@[grind_mono→]
theorem publishCompromisedMessages.loopInv_le
  [ExecTrace.Def] [ProofTrace.Def]
  [ExecTrace has% Compromise]
  (handle : Nat)
  (numbers: List Nat)
  (x: numbers.Cursor × PUnit)
  (tr1 tr2: ProofTrace)
  : tr1 ≤ tr2 →
    publishCompromisedMessages.loopInv handle numbers x tr1 →
    publishCompromisedMessages.loopInv handle numbers x tr2
:= by
  intro h_le inv_pre
  rw[loopInv]
  rw[loopInv] at inv_pre
  grind [participantConfidentialityCompromised.mono, publishCompromisedMessages.loopInv]

omit [Bytes.Def] in
theorem entry_at_implies_erase_entry_at_generic
  (ExecT : Type)
  [ExecTrace.Def] [ExecTrace.Has ExecT] [ProofTrace.Def]
  [inst : ProofTrace.Part ExecT ExecT]
  [ExecEntryAssociatedWithProofEntry ExecT ExecT]
  [ProofTrace.Has ExecT]
  (h : inst = ProofTrace.Part.default ExecT)
  (tr : ProofTrace) (x:Nat) (entry: ExecT)
  (h_at?_x : tr.at? x = some entry)
  : tr.erase.at? x = some entry
  := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff]
    grind[ProofTrace.Part.erase]

@[grind .]
theorem entry_at_implies_erase_entry_at
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ProofTrace.Def] [ProofTrace.Has TracePart.Exec]
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Proof) (h_at?_x : tr.at? x = some entry) : tr.erase.at? x = some entry
  := by
    apply entry_at_implies_erase_entry_at_generic (ExecT:=TracePart.Exec) (inst:=ProofTrace.Part.default TracePart.Exec) (by grind)
    grind

omit [Bytes.Def] in
@[grind .]
theorem Compromise.entry_at_implies_erase_entry_at
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ProofTrace.Def] [ProofTrace.Has TracePart.Exec]
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Proof) (h_at?_x : tr.at? x = some entry) : tr.erase.at? x = some entry
  := by
    apply entry_at_implies_erase_entry_at_generic (ExecT:=TracePart.Exec) (inst:=ProofTrace.Part.default TracePart.Exec) (by grind)
    grind[ProofTrace.Part.erase]

@[grind .]
theorem erase_entry_at_implies_entry_at
  [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ProofTrace.Def]
  [ProofTrace.Has TracePart.Exec]
  (tr : ProofTrace) (x:Nat) (entry: TracePart.Exec)
  (h_at?_x : tr.erase.at? x = some entry)
  : tr.at? x = some entry := by
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase] at h_at?_x
    simp[Trace.at?_eq_some_iff]
    grind


@[instance]
theorem tryPublishMessage_ParticipantCompromised.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (participant: Participant) (msg_handle: Nat)
  : HoareTriple
    (tryPublishMessage_ParticipantCompromised participant msg_handle)
    (fun tr => participantConfidentialityCompromised tr.erase participant)
    (fun _i _tr => True)
:= by
  unfold tryPublishMessage_ParticipantCompromised

  -- getEntry comp_handle
  step

  split
  . split
    . rename_i entry getEntry_post h
      simp at getEntry_post
      obtain ⟨msg_proof_entry, entry_eq_proof_entry, proof_entry_inv, proof_entry_at⟩ := getEntry_post
      mark_non_monotone proof_entry_inv
      step by
        simp[Bytes.Publishable]
        simp[Trace.Invariant.Part.Invariant] at proof_entry_inv
        have : msg_proof_entry.payload = entry.payload := by
          rw[entry_eq_proof_entry]
          simp[ProofTrace.Part.erase]
          done
        have : msg_proof_entry.receiver = entry.receiver := by
          rw[entry_eq_proof_entry]
          simp[ProofTrace.Part.erase]
          done

        constructor
        . grind
        . obtain honest | from_attacker := proof_entry_inv <;>
          . have : (ConfidentialCommunicationLabel participant msg_handle).IsCorrupt tr.erase := by
              simp[ConfidentialCommunicationLabel]
              refine ⟨msg_proof_entry, ?_⟩
              grind
            have : (ConfidentialPreparedCommunicationLabel participant).IsCorrupt tr.erase := by
              simp[ConfidentialPreparedCommunicationLabel]
              refine ⟨msg_handle, ?_⟩
              grind
            grind[Bytes.KnowableBy, Label.CanFlow]

      step
      trivial
    . rename_i h_optentry _
      clear h_optentry
      step
      trivial

  . rename_i h_optentry
    clear h_optentry
    step
    trivial


@[instance]
theorem tryPublishMessage_SingleMessageCompromised.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (participant : Participant) (msg_handle: Nat)
  : HoareTriple
    (tryPublishMessage_SingleMessageCompromised participant msg_handle)
    (fun tr => singleMessageConfidentialityCompromised tr.erase participant msg_handle)
    (fun _i _tr => True)
:= by
  unfold tryPublishMessage_SingleMessageCompromised

  -- getEntry comp_handle
  step

  split
  . rename_i entry getEntry_post
    simp at getEntry_post
    obtain ⟨msg_proof_entry, entry_eq_proof_entry, proof_entry_inv, proof_entry_at⟩ := getEntry_post
    mark_non_monotone proof_entry_inv

    split
    . step by
        simp[Bytes.Publishable]
        simp[Trace.Invariant.Part.Invariant] at proof_entry_inv
        have : msg_proof_entry.payload = entry.payload := by
          rw[entry_eq_proof_entry]
          simp[ProofTrace.Part.erase]
          done
        have : msg_proof_entry.receiver = entry.receiver := by
          rw[entry_eq_proof_entry]
          simp[ProofTrace.Part.erase]
          done

        constructor
        . grind
        . obtain honest | from_attacker := proof_entry_inv <;>
          . have : (ConfidentialCommunicationLabel participant msg_handle).IsCorrupt tr.erase := by
              simp[ConfidentialCommunicationLabel]
              refine ⟨msg_proof_entry, ?_⟩
              grind
            have : (ConfidentialPreparedCommunicationLabel participant).IsCorrupt tr.erase := by
              simp[ConfidentialPreparedCommunicationLabel]
              refine ⟨msg_handle, ?_⟩
              grind
            grind[Bytes.KnowableBy, Label.CanFlow]
      step
      trivial

    step
    trivial

  . rename_i h_optentry
    clear h_optentry
    step
    trivial
  done







@[instance]
theorem tryPublishCompromisedMessage.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (comp_handle msg_handle: Nat)
  : HoareTriple
    (tryPublishCompromisedMessage comp_handle msg_handle)
    (fun _tr => True)
    (fun _i _tr => True)
:= by
  unfold tryPublishCompromisedMessage

  -- getEntry comp_handle
  step

  split
  . -- Event.Authenticated entry
    step
    trivial


  . -- Event.Confidentiality
    rename_i comp_entry participant getEntry_post
    have : participantConfidentialityCompromisedAt tr.erase participant comp_handle := by
      dsimp only[getEntryExtended.post] at *
      obtain ⟨proofEntry, entry_eq, _⟩ := getEntry_post
      have : proofEntry = Compromise.Event.Confidentiality participant := by
        simp [ProofTrace.Part.erase] at entry_eq
        grind
      grind

    -- getEntry?
    step by
      grind[participantConfidentialityCompromised, Compromise.Event.participant]

    trivial

  . -- Event.MessageConfidentiality
    split
    . rename_i participant comp_message_handle getEntry_post handles_eq
      have : singleMessageConfidentialityCompromisedAt tr.erase participant comp_message_handle comp_handle := by
        dsimp only[getEntryExtended.post] at *
        obtain ⟨comp_proof_entry, entry_eq, _⟩ := getEntry_post
        have : comp_proof_entry = Compromise.Event.MessageConfidentiality participant comp_message_handle := by
          simp [ProofTrace.Part.erase] at entry_eq
          grind
        simp[singleMessageConfidentialityCompromisedAt]
        grind
        done

      step by grind[singleMessageConfidentialityCompromised]

      trivial
    . step
      trivial
  done



@[instance]
theorem publishCompromisedMessages.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% Network]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Exec]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Exec]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (comp_handle: Nat)
  : HoareTriple
    (publishCompromisedMessages comp_handle)
    (fun tr => ∃ participant, participantConfidentialityCompromisedAt tr.erase participant comp_handle)
    (fun _i _tr => True)
:= by
  unfold publishCompromisedMessages

  step with ⟨({
    Inv  := loopInv comp_handle (0...comp_handle).toList, step := ?_
  }: LoopInvariantAndProof _ _) ⟩ by
    trivial

  step by grind
  trivial

  -- proof for loop step
  where finally
  . intro pref cur suff h b
    -- tryPublishCompromisedMessage
    step

    -- pure
    step
    cases x <;> simp[loopInv]
    done
  done



@[instance]
theorem compromiseParticipantConfidentiality.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ExecTrace has% Network]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [ProofTrace.Has Network.TracePart.Exec]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has Network.TracePart.Exec]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (participant: Participant)
  : HoareTriple (compromiseParticipantConfidentiality participant)
    (fun _ => True)
    (fun _ tr => participantConfidentialityCompromised tr.erase participant )
:= by
  unfold compromiseParticipantConfidentiality

  -- appendEntry
  let entry := Compromise.Event.Confidentiality participant
  step with ⟨ fun _ => entry ⟩ by
    simp[Trace.Invariant.Part.Invariant, ProofTrace.Part.erase]
    grind

  -- publishCompromisedMessages
  step by
    refine ⟨participant,?_⟩
    grind

  -- pure
  step

  unfold participantConfidentialityCompromised participantConfidentialityCompromisedAt
  have h_at?_r : tr.at? r = some (Compromise.Event.Confidentiality participant) := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_at_erase?_x : tr.erase.at? r = some (Compromise.Event.Confidentiality participant) := by
    simp[Trace.at?_eq_some_iff] at h_at?_r
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind

  grind


@[instance]
theorem sendAuthenticatedConfidentialAttacker.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  (sender receiver: Participant)
  (msg: Bytes) (comp_handle: Nat)
  : HoareTriple
    (sendAuthenticatedConfidentialAttacker sender receiver msg comp_handle)
    (fun tr => msg.Publishable tr)
    (fun i tr => authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedConfidentialAttacker
  dsimp only
  -- getEntry
  step
  -- guard
  step
  -- getTimestamp
  step
  -- appendEntry
  let entry : TracePart.Exec := ({sender, receiver, payload:=msg, confidentiality_nonce, from_attacker:=true}:TracePart.Exec)
  step with ⟨ fun _ => entry ⟩ by
    intro _
    simp_all[getEntryExtended.post, ProofTrace.Part.erase]
    constructor
    . grind
    simp [Trace.Invariant.Part.Invariant]
    refine ⟨ ?_, ?_, ?_⟩
    . grind
    . simp[participantAuthenticationCompromised, participantAuthenticationCompromisedAt]
      exists comp_handle
      grind
    . simp[Bytes.Publishable]
      constructor
      grind
      apply Label.canFlow_trans _ Label.pub
      grind
      grind
  grind[Trace.at?_erase_eq_none]

section
variable
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]
  [ProofTrace.Has TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]

@[expose]
def sendAuthenticatedConfidential.pre
  (sender receiver : Participant)
  (msg : Bytes) (tr:ProofTrace)
  := -- has to be ensured by higher layer, mainly concerning message label
      msg.KnowableBy (ConfidentialPreparedCommunicationLabel receiver) tr
      ∧ CommunicationInvariants.authenticated tr sender receiver msg
      ∧ CommunicationInvariants.confidential tr sender receiver msg


omit [Trace.Invariant.Def] [ProofTrace.Has TracePart.Proof] [Trace.Invariant.Has TracePart.Proof] in
@[grind_mono→]
theorem sendAuthenticatedConfidential.pre.mono
  (sender receiver : Participant) (msg : Bytes) (tr1 tr2 : ProofTrace) :
  tr1 ≤ tr2 →
  sendAuthenticatedConfidential.pre sender receiver msg tr1 →
  sendAuthenticatedConfidential.pre sender receiver msg tr2
:= by
  simp[sendAuthenticatedConfidential.pre]
  intro le first
  grind[grind_mono]

@[instance]
theorem sendAuthenticatedConfidential.proof
  (sender receiver: Participant)
  (msg: Bytes)
  : HoareTriple
    (sendAuthenticatedConfidential sender receiver msg)
    (fun tr =>
      -- has to be ensured by higher layer, mainly concerning message label
      msg.KnowableBy (ConfidentialPreparedCommunicationLabel receiver) tr
      ∧ CommunicationInvariants.authenticated tr sender receiver msg
      ∧ CommunicationInvariants.confidential tr sender receiver msg)
    (fun i tr => authenticatedConfidentialMessageSentAt tr.erase sender receiver msg i)
:= by
  apply HoareTriple.mk
  unfold sendAuthenticatedConfidential
  dsimp only

  -- cannot mark pre non_monotone otherwise
  unfold Triple
  intro tr pre inv

  -- facts from precondition
  obtain ⟨⟨bytes_inv, canflow⟩, hl_inv⟩ := pre

  -- getTimestamp
  step

  -- appendEntry
  let entry : TracePart.Exec := {sender, receiver, payload:=msg, confidentiality_nonce, from_attacker:=false}
  step with ⟨ fun _ => entry ⟩ by
    simp_all [ProofTrace.Part.erase, Trace.Invariant.Part.Invariant]
    refine ⟨?_,?_,?_,?_⟩
    . grind
    . grind
    . grind
    . grind [Label.canFlow_trans, ConfidentialPreparedCommunicationLabel_canflow_ConfidentialCommunicationLabel]
  unfold authenticatedConfidentialMessageSentAt
  have h_at?_x : tr.at? x = some entry := by assumption
  -- TODO: make this a reusable theorem? (also needed for receiveAuthenticatedConfidential)
  have h_at_erase?_x : tr.erase.at? x = some entry := by
    simp[Trace.at?_eq_some_iff] at h_at?_x
    simp[Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase]
    grind
  grind
end

variable
  [ExecTrace.Def] [ProofTrace.Def]
  [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]
  [CommunicationInvariants]
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Compromise]

@[expose]
def receiveAuthenticatedConfidential.post
  -- explicitly add Bytes.Invariants.Lawful for monotonicity because .mono needs it
  [Bytes.Invariants.Lawful]
  (sender receiver : Participant)
  (handle: Nat)
  (msg : Bytes) (tr:ProofTrace)
  :=  ( msg.Invariant tr) ∧ (
      ( authenticatedConfidentialMessageSentAt tr.erase sender receiver msg handle ∧
        CommunicationInvariants.authenticated tr sender receiver msg ∧
        CommunicationInvariants.confidential tr sender receiver msg ∧
        msg.KnowableBy (ConfidentialPreparedCommunicationLabel receiver) tr
      ) ∨ (
        authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver msg handle ∧
        msg.Publishable tr
      )
      )

@[grind_mono→]
theorem receiveAuthenticatedConfidential.post.mono
  (sender receiver : Participant) (handle: Nat) (msg : Bytes) (tr1 tr2 : ProofTrace) :
  tr1 ≤ tr2 →
  receiveAuthenticatedConfidential.post sender receiver handle msg tr1 →
  receiveAuthenticatedConfidential.post sender receiver handle msg tr2
:= by
  unfold post
  intro le first
  obtain ⟨ _, honest | from_attacker ⟩ := first
  . refine ⟨ ?_, ?_⟩
    . grind[Bytes.Invariant.mono_fast]
    . left
      grind[CommunicationInvariants.authenticated_mono, CommunicationInvariants.confidential_mono]
  . refine ⟨ ?_, ?_⟩
    . grind[Bytes.Invariant.mono_fast]
    . right
      grind

variable [Trace.Invariant.Def]

@[instance]
theorem receiveAuthenticatedConfidential.proof
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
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
  obtain h_entry : getEntryExtended.post handle entry tr := by assumption
  obtain ⟨ proof_entry, h_entry ⟩ := h_entry
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  have entry_at_handle : tr.erase.at? handle = some entry := by grind[Trace.at?_erase_eq_some]
  clear h_entry
  -- guard
  step
  step
  -- pure
  step
  have h_entry_at : tr.at? handle = some proof_entry := by grind[Trace.at?_erase_eq_some]
  have entry_inv : Trace.Invariant.Part.Invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    grind[Trace.at?_eq_some_iff, Trace.invariant_at, Trace.Invariant.Has.invariant_commutes]
  simp only[Trace.Invariant.Part.Invariant] at entry_inv
  have : x = proof_entry.payload := by grind
  have : x = entry.payload := by grind
  have : x.Invariant tr := by grind
  refine ⟨by grind, ?_⟩
  obtain honest | from_attacker := entry_inv
  . left
    refine ⟨ ?_, ?_, ?_, ?_⟩
    . -- proves sentAt from entry_at_handle and equalities
      simp[authenticatedConfidentialMessageSentAt]
      exists entry.confidentiality_nonce
      subst sender receiver
      subst x
      have : entry.from_attacker = false := by grind
      rw[←this]
      assumption
    . grind[grind_mono]
    . grind[grind_mono]
    . grind[Trace.erase_prefix]
  . right
    -- proves sentByAttackerAt from entry_at_handle and equalities
    simp[authenticatedConfidentialMessageSentByAttackerAt]
    constructor
    exists entry.confidentiality_nonce
    subst sender receiver
    subst x
    have : entry.from_attacker = true := by grind
    rw[←this]
    assumption
    grind


@[instance]
theorem receiveAuthenticatedConfidentialAttacker.proof
  [ProofTrace.Has TracePart.Proof]
  [ProofTrace.Has Compromise.TracePart.Proof]
  [Trace.Invariant.Has TracePart.Proof]
  [Trace.Invariant.Has Compromise.TracePart.Proof]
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
  obtain h_entry : getEntryExtended.post handle entry tr := by assumption
  obtain ⟨ proof_entry, h_entry ⟩ := h_entry
  rename_i p; clear p
  have : tr.at? handle = some proof_entry := by grind
  have entry_at_handle : tr.erase.at? handle = some entry := by grind[Trace.at?_erase_eq_some]
  clear h_entry
  -- guard
  step
  step
  -- pure
  step
  have entry_at_handle : tr.erase.at? handle = some entry := by grind[Trace.at?_erase_eq_some]
  have h_entry_at : tr.at? handle = some proof_entry := by assumption
  have entry_inv : Trace.Invariant.Part.Invariant (tr.prefix handle) proof_entry := by
    let i := Trace.invariant_at tr handle (by grind) h
    grind[Trace.at?_eq_some_iff, Trace.invariant_at, Trace.Invariant.Has.invariant_commutes]
  simp[Trace.Invariant.Part.Invariant] at entry_inv
  have : x = entry.payload := by grind
  have : receiver = entry.receiver := by grind
  have : x.Invariant tr := by grind
  refine ⟨by grind, ?_⟩
  obtain honest | from_attacker := entry_inv
  . left
    refine ⟨?_,?_,?_,?_⟩
    . grind[AuthenticatedConfidential.TracePart.Exec]
    . grind[CommunicationInvariants.authenticated_mono]
    . grind[CommunicationInvariants.confidential_mono]
    . grind
  . right
    grind[AuthenticatedConfidential.TracePart.Exec]


end Proof
