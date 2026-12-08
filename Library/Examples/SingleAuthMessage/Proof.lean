module

import DY.Meta
public import Library.Communication.Authenticated
public import Library.Examples.SingleAuthMessage.Specification
import all Library.Examples.SingleAuthMessage.Specification

namespace DY.Example.SingleAuthMessage

open DY.Comparse

-- Future work: the following section is boilerplate that could be meta-programmed
public section ProofTraceConfig

class HasProofTrace extends HasExecTrace where
  [traceProof: ProofTraceTypes]
  [traceProof0: ProofTraceTypes.Has Network.ProofEntryT]
  [traceProof1: ProofTraceTypes.Has Communication.Authenticated.ProofEntryT]
  [traceProof2: ProofTraceTypes.Has Communication.Authenticated.Compromise.ProofEntryT]
  [traceProof3: ProofTraceTypes.Has Random.ProofEntryT]
  [traceProof4: ProofTraceTypes.Has (ProtocolEvent.ProofEntryT single_message_send_event)]
  [traceProof5: ProofTraceTypes.Has (ProtocolEvent.ProofEntryT single_message_receive_event)]
  [traceProof6: ProofTraceTypes.Has (PersistentLocalState.CompromisableState.ProofEntryT single_message_state)]

attribute [reducible, scoped instance] HasProofTrace.traceProof
attribute [reducible, scoped instance] HasProofTrace.traceProof0
attribute [reducible, scoped instance] HasProofTrace.traceProof1
attribute [reducible, scoped instance] HasProofTrace.traceProof2
attribute [reducible, scoped instance] HasProofTrace.traceProof3
attribute [reducible, scoped instance] HasProofTrace.traceProof4
attribute [reducible, scoped instance] HasProofTrace.traceProof5
attribute [reducible, scoped instance] HasProofTrace.traceProof6

end ProofTraceConfig

public section BytesInvariants

variable [HasProofTrace]

@[simp]
def authenticatedLabel
  (_me _other: Participant)
  : Label := Label.pub



end BytesInvariants

-- Future work: the following section is boilerplate that could be meta-programmed
public section BytesInvariantsConfig

class HasBytesInvariants extends HasProofTrace where
  [bytesInv: BytesInvariants]
  [bytesInvProof: BytesInvariantsProofs]
  [bytesInv0: BytesInvariants.Has Random.invariants]
  [bytesInv1: BytesInvariants.Has Literal.invariants]
  [bytesInv2: BytesInvariants.Has Concat.invariants]

attribute [reducible, scoped instance] HasBytesInvariants.bytesInv
attribute [           scoped instance] HasBytesInvariants.bytesInvProof
attribute [           scoped instance] HasBytesInvariants.bytesInv0
attribute [           scoped instance] HasBytesInvariants.bytesInv1
attribute [           scoped instance] HasBytesInvariants.bytesInv2

end BytesInvariantsConfig

public section TraceInvariant

variable [HasBytesInvariants]

-- State Invariants
instance single_message_state.Invariant : PersistentLocalState.CompromisableLocalStateInv single_message_state where
    invariant me st tr := let msg := st.msg; let sender := st.sender
        Comparse.IsWellFormed Bytes.Publishable st tr ∧ (
          tr.erase.EventLogged ({ sender:=st.sender, msg:=st.msg } : single_message_send_event)
          ∨ Communication.Authenticated.participantCompromised tr.erase st.sender
        )
    invariant_later := by grind[Bytes.Publishable_later_fast, Trace.EventLogged_le, Communication.Authenticated.participantCompromised_le]
    invariant_implies_KnowableBy me st tr := by grind[canFlowTrans]

-- Event Invariants
instance single_message_send_event.Invariant : ProtocolEvent.EventInv (single_message_send_event) where
  invariant tr ev := Bytes.Publishable ev.msg.payload tr

instance single_message_receive_event.Invariant : ProtocolEvent.EventInv (single_message_receive_event) where
  invariant tr ev := Bytes.Publishable ev.msg.payload tr ∧ (
      tr.erase.EventLogged ({ sender:=ev.sender, msg:=ev.msg } : single_message_send_event )
      ∨ Communication.Authenticated.participantCompromised tr.erase ev.sender
    )

instance : Communication.Authenticated.CommunicationInvariants where
  authenticated tr sender receiver bytes :=
    Trace.EventLogged ({sender, msg:={payload:=bytes}} : single_message_send_event) tr.erase
    ∨ Communication.Authenticated.participantCompromised tr.erase sender
  authenticated_later := by
    grind[Communication.Authenticated.participantCompromised_le, Trace.EventLogged_le, Communication.Authenticated.authenticatedMessageSentAt_le, Communication.Authenticated.participantCompromised_le]


-- monotonicity
theorem single_message_state_inv_imp_Invariant
  (tr : ProofTrace) (participant: Participant) (st: single_message_state)
  : PersistentLocalState.LocalStateInv.invariant participant st tr → st.msg.payload.Invariant tr
:= by simp [PersistentLocalState.LocalStateInv.invariant]; grind

grind_pattern [grind_later] single_message_state_inv_imp_Invariant => PersistentLocalState.LocalStateInv.invariant participant st tr

theorem single_message_send_event_inv_imp_Invariant
  (tr : ProofTrace) (st: single_message_send_event)
  : ProtocolEvent.EventInv.invariant tr st → st.msg.payload.Invariant tr
:= by simp [ProtocolEvent.EventInv.invariant]; grind

grind_pattern [grind_later] single_message_send_event_inv_imp_Invariant => ProtocolEvent.EventInv.invariant tr st

theorem single_message_receive_event_inv_imp_Invariant
  (tr : ProofTrace) (st: single_message_receive_event)
  : ProtocolEvent.EventInv.invariant tr st → st.msg.payload.Invariant tr
:= by simp [ProtocolEvent.EventInv.invariant]; grind

grind_pattern [grind_later] single_message_receive_event_inv_imp_Invariant => ProtocolEvent.EventInv.invariant tr st

end TraceInvariant

-- Future work: the following section is boilerplate that could be meta-programmed
public section TraceInvariantConfig

class HasTraceInvariant extends HasBytesInvariants where
  [traceInv: TraceInvariant]
  [traceInv0: TraceInvariant.Has Network.ProofEntryT]
  [traceInv1: TraceInvariant.Has Communication.Authenticated.ProofEntryT]
  [traceInv2: TraceInvariant.Has Communication.Authenticated.Compromise.ProofEntryT]
  [traceInv3: TraceInvariant.Has Random.ProofEntryT]
  [traceInv4: TraceInvariant.Has (ProtocolEvent.ProofEntryT single_message_send_event)]
  [traceInv5: TraceInvariant.Has (ProtocolEvent.ProofEntryT single_message_receive_event)]
  [traceInv6: TraceInvariant.Has (PersistentLocalState.CompromisableState.ProofEntryT single_message_state)]
  [attBaseThm: BaseAttackerKnowledgeTheorem]
  [attThm: AttackerKnowledgeTheorem]

attribute [reducible, scoped instance] HasTraceInvariant.traceInv
attribute [           scoped instance] HasTraceInvariant.traceInv0
attribute [           scoped instance] HasTraceInvariant.traceInv1
attribute [           scoped instance] HasTraceInvariant.traceInv2
attribute [           scoped instance] HasTraceInvariant.traceInv3
attribute [           scoped instance] HasTraceInvariant.traceInv4
attribute [           scoped instance] HasTraceInvariant.traceInv5
attribute [           scoped instance] HasTraceInvariant.traceInv6
attribute [           scoped instance] HasTraceInvariant.attBaseThm
attribute [           scoped instance] HasTraceInvariant.attThm

end TraceInvariantConfig

public section Proofs

variable [HasTraceInvariant]

@[instance]
theorem prepare_message.proof (sender receiver : Participant)
  : HoareTriple
    (prepare_message sender receiver)
    (fun _ => True)
    (fun _state_id _tr => True)
  := by
      apply HoareTriple.mk
      unfold prepare_message
      -- Random.genRand
      step with ⟨ fun _ => Label.pub, Usage.nothing ⟩
      -- ProtocolEvent.logEvent
      step_intro
      hoist; step_intro
      step by
        simp [ProtocolEvent.EventInv.invariant]
        grind [single_message_send_event]
      -- PersistentLocalState.storeLocalState
      step by
        simp only [PersistentLocalState.LocalStateInv.invariant]
        repeat apply And.intro; grind
        grind
      trivial

-- lemma
theorem single_message_state_invariant_implies_sendAuthenticated_precondition
  [TraceInvariant] [TraceInvariant.Has Communication.Authenticated.Compromise.ProofEntryT] [TraceInvariant.Has Communication.Authenticated.ProofEntryT]
  (tr : ProofTrace) (st: single_message_state) (receiver : Participant)
  : tr.Invariant
    → single_message_state.Invariant.invariant st.sender st tr
    → Communication.Authenticated.sendAuthenticated.pre st.sender receiver st.msg.payload tr
    := by
        intro h st_inv
        simp[PersistentLocalState.LocalStateInv.invariant] at st_inv
        have : Trace.EventLogged ({sender:=st.sender, msg:=st.msg} : single_message_send_event) tr.erase
               ∨ Communication.Authenticated.participantCompromised tr.erase st.sender := by
          grind
        have hl_inv : Communication.Authenticated.CommunicationInvariants.authenticated tr st.sender receiver st.msg.payload := by
          simp[Communication.Authenticated.CommunicationInvariants.authenticated]
          exact this
        simp [Communication.Authenticated.CommunicationInvariants.authenticated] at hl_inv
        constructor
        . grind
        . exact hl_inv

@[instance]
theorem send_message.proof (sender receiver: Participant) (state_id: Nat)
  : HoareTriple
    (send_message sender receiver state_id)
    (fun _ => True)
    (fun _ _ => True)
  := by
    apply HoareTriple.mk
    unfold send_message
    -- PersistentLocalState.getLocalState
    step
    -- guard
    step with ⟨ ⟩
    -- Communication.sendAuthenticated
    hoist; step_intro
    step with ⟨ ⟩ by
      subst msg sender
      apply single_message_state_invariant_implies_sendAuthenticated_precondition
      . assumption
      . assumption
    trivial

-- lemma
theorem receiveAuthenticatedPost_implies_receive_event_invariant
  [TraceInvariant]
  [TraceInvariant.Has Communication.Authenticated.Compromise.ProofEntryT]
  [TraceInvariant.Has Communication.Authenticated.ProofEntryT]
  (tr : ProofTrace) (sender receiver : Participant) (msg: Bytes) (handle: Nat)
  : tr.Invariant
    → Communication.Authenticated.receiveAuthenticated.post sender handle msg tr
    → ProtocolEvent.EventInv.invariant tr ({sender, receiver, msg:={payload:=msg}}: single_message_receive_event)
    := by
        intro h receiveAuthenticatedPost
        simp [ProtocolEvent.EventInv.invariant]
        simp[Communication.Authenticated.receiveAuthenticated.post] at receiveAuthenticatedPost
        constructor
        . grind
        unfold Trace.EventLogged
        obtain ⟨ pub, ⟨ receiver', sent ⟩ | comp ⟩ := receiveAuthenticatedPost
        . have auth_sent_imp_send_event := Communication.Authenticated.authenticatedMessageSentAt_imp_CommunicationInvariants sender receiver' msg handle tr h
          let inv := auth_sent_imp_send_event (by grind)
          simp[Communication.Authenticated.CommunicationInvariants.authenticated] at inv
          grind[Trace.EventLogged_le, Communication.Authenticated.participantCompromised_le]
        . grind

@[instance]
theorem receive_message.proof
  (sender receiver : Participant) (handle: Nat)
  : HoareTriple
    (receive_message sender receiver handle)
    (fun _ => True)
    (fun _h _tr => True)
  := by
      apply HoareTriple.mk
      unfold receive_message
      -- CommunicationreceiveAuthenticated
      step with ⟨ ⟩
      step_intro
      -- ProtocolEvent.logEvent
      hoist; step_intro
      step with ⟨ ⟩ by
        apply receiveAuthenticatedPost_implies_receive_event_invariant
        . assumption
        . assumption
      -- PersistentLocalState.storeLocalState
      hoist; step_intro
      have : single_message_state.Invariant.invariant receiver state tr := by
        simp[PersistentLocalState.LocalStateInv.invariant]
        rename_i h_r
        let recv_event_inv := Trace.EventLogged_imp_EventInv ev tr h h_r
        simp[ProtocolEvent.EventInv.invariant] at recv_event_inv
        grind[Trace.EventLogged_le, Communication.Authenticated.participantCompromised_le]
      step with ⟨ ⟩ by grind
      grind


end Proofs

section Reachability

variable [HasTraceInvariant]

-- Future work: the following section is boilerplate that could be meta-programmed
section

-- ReachableImpliesInvariant.mk requires postcondition to be (fun _ _ => True)
public instance: ReachableImpliesInvariant prepare_message.reachability := .mk (fun (sender, receiver) => prepare_message.proof sender receiver)
public instance: ReachableImpliesInvariant send_message.reachability := .mk (fun (sender, receiver, s_id) => send_message.proof sender receiver s_id)
public instance: ReachableImpliesInvariant receive_message.reachability := .mk (fun (sender, receiver, s_id) => receive_message.proof sender receiver s_id)

end

#combine into ReachabilityTheorem from
  Network,
  Communication.Authenticated,
  prepare_message,
  send_message,
  receive_message,

end Reachability

section LabelLemma

variable [HasTraceInvariant]

end LabelLemma

end DY.Example.SingleAuthMessage
