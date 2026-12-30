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
  [traceProof: ProofTrace.Def]
  [traceProof0: ProofTrace has% Network]
  [traceProof1: ProofTrace has% Communication.Authenticated]
  [traceProof2: ProofTrace has% Communication.Authenticated.Compromise]
  [traceProof3: ProofTrace has% Random]
  [traceProof4: ProofTrace has% ProtocolEvent single_message_send_event]
  [traceProof5: ProofTrace has% ProtocolEvent single_message_receive_event]
  [traceProof6: ProofTrace has% PersistentLocalState.CompromisableState single_message_state]

attribute [reducible, scoped instance] HasProofTrace.traceProof
attribute [reducible, scoped instance] HasProofTrace.traceProof0
attribute [reducible, scoped instance] HasProofTrace.traceProof1
attribute [reducible, scoped instance] HasProofTrace.traceProof2
attribute [reducible, scoped instance] HasProofTrace.traceProof3
attribute [reducible, scoped instance] HasProofTrace.traceProof4
attribute [reducible, scoped instance] HasProofTrace.traceProof5
attribute [reducible, scoped instance] HasProofTrace.traceProof6

end ProofTraceConfig

public section Bytes.Invariants.Def

variable [HasProofTrace]

@[simp]
def authenticatedLabel
  (_me _other: Participant)
  : Label := Label.pub



end Bytes.Invariants.Def

-- Future work: the following section is boilerplate that could be meta-programmed
public section Bytes.Invariants.DefConfig

class HasBytesInvariants extends HasProofTrace where
  [bytesInv: Bytes.Invariants.Def]
  [bytesInvProof: Bytes.Invariants.Lawful]
  [bytesInv0: Bytes.Invariants has% Random]
  [bytesInv1: Bytes.Invariants has% Literal]
  [bytesInv2: Bytes.Invariants has% Concat]

attribute [reducible, scoped instance] HasBytesInvariants.bytesInv
attribute [           scoped instance] HasBytesInvariants.bytesInvProof
attribute [           scoped instance] HasBytesInvariants.bytesInv0
attribute [           scoped instance] HasBytesInvariants.bytesInv1
attribute [           scoped instance] HasBytesInvariants.bytesInv2

end Bytes.Invariants.DefConfig

public section Trace.Invariant

variable [HasBytesInvariants]

-- State Invariants
instance single_message_state.Invariant : PersistentLocalState.CompromisableLocalStateInv single_message_state where
    Invariant me st tr := let msg := st.msg; let sender := st.sender
        Comparse.IsWellFormed Bytes.Publishable st tr ∧ (
          tr.erase.EventLogged ({ sender:=st.sender, msg:=st.msg } : single_message_send_event)
          ∨ Communication.Authenticated.participantCompromised tr.erase st.sender
        )
    invariant_mono := by grind[Bytes.Publishable.mono_fast, Trace.EventLogged.mono, Communication.Authenticated.participantCompromised.mono]
    knowableBy_of_invariant me st tr := by grind[Label.canFlow_trans]

-- Event Invariants
instance single_message_send_event.Invariant : ProtocolEvent.EventInv (single_message_send_event) where
  Invariant tr ev := Bytes.Publishable ev.msg.payload tr

instance single_message_receive_event.Invariant : ProtocolEvent.EventInv (single_message_receive_event) where
  Invariant tr ev := Bytes.Publishable ev.msg.payload tr ∧ (
      tr.erase.EventLogged ({ sender:=ev.sender, msg:=ev.msg } : single_message_send_event )
      ∨ Communication.Authenticated.participantCompromised tr.erase ev.sender
    )

instance : Communication.Authenticated.CommunicationInvariants where
  authenticated tr sender receiver bytes :=
    Trace.EventLogged ({sender, msg:={payload:=bytes}} : single_message_send_event) tr.erase
    ∨ Communication.Authenticated.participantCompromised tr.erase sender
  authenticated_mono := by
    grind[Communication.Authenticated.participantCompromised.mono, Trace.EventLogged.mono, Communication.Authenticated.authenticatedMessageSent.mono, Communication.Authenticated.participantCompromised.mono]


-- monotonicity
theorem single_message_state_inv_imp_Invariant
  (tr : ProofTrace) (participant: Participant) (st: single_message_state)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → st.msg.payload.Invariant tr
:= by simp [PersistentLocalState.LocalStateInv.Invariant]; grind

grind_pattern [grind_mono] single_message_state_inv_imp_Invariant => PersistentLocalState.LocalStateInv.Invariant participant st tr

theorem single_message_send_event_inv_imp_Invariant
  (tr : ProofTrace) (st: single_message_send_event)
  : ProtocolEvent.EventInv.Invariant tr st → st.msg.payload.Invariant tr
:= by simp [ProtocolEvent.EventInv.Invariant]; grind

grind_pattern [grind_mono] single_message_send_event_inv_imp_Invariant => ProtocolEvent.EventInv.Invariant tr st

theorem single_message_receive_event_inv_imp_Invariant
  (tr : ProofTrace) (st: single_message_receive_event)
  : ProtocolEvent.EventInv.Invariant tr st → st.msg.payload.Invariant tr
:= by simp [ProtocolEvent.EventInv.Invariant]; grind

grind_pattern [grind_mono] single_message_receive_event_inv_imp_Invariant => ProtocolEvent.EventInv.Invariant tr st

end Trace.Invariant

-- Future work: the following section is boilerplate that could be meta-programmed
public section Trace.InvariantConfig

class HasTraceInvariant extends HasBytesInvariants where
  [traceInv: Trace.Invariant.Def]
  [traceInv0: Trace.Invariant has% Network]
  [traceInv1: Trace.Invariant has% Communication.Authenticated]
  [traceInv2: Trace.Invariant has% Communication.Authenticated.Compromise]
  [traceInv3: Trace.Invariant has% Random]
  [traceInv4: Trace.Invariant has% ProtocolEvent single_message_send_event]
  [traceInv5: Trace.Invariant has% ProtocolEvent single_message_receive_event]
  [traceInv6: Trace.Invariant has% PersistentLocalState.CompromisableState single_message_state]
  [attBaseThm: Trace.publishable_of_baseAttackerKnows.Proof]
  [attThm: Bytes.AttackerKnows.Def]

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

end Trace.InvariantConfig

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
        simp [ProtocolEvent.EventInv.Invariant]
        grind [single_message_send_event]
      -- PersistentLocalState.storeLocalState
      step by
        simp only [PersistentLocalState.LocalStateInv.Invariant]
        repeat apply And.intro; grind
        grind
      trivial

-- lemma
theorem single_message_state_invariant_implies_sendAuthenticated_precondition
  [Trace.Invariant.Def] [Trace.Invariant has% Communication.Authenticated.Compromise] [Trace.Invariant has% Communication.Authenticated]
  (tr : ProofTrace) (st: single_message_state) (receiver : Participant)
  : tr.Invariant
    → single_message_state.Invariant.Invariant st.sender st tr
    → Communication.Authenticated.sendAuthenticated.pre st.sender receiver st.msg.payload tr
    := by
        intro h st_inv
        simp[PersistentLocalState.LocalStateInv.Invariant] at st_inv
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
  [Trace.Invariant.Def]
  [Trace.Invariant has% Communication.Authenticated.Compromise]
  [Trace.Invariant has% Communication.Authenticated]
  (tr : ProofTrace) (sender receiver : Participant) (msg: Bytes) (handle: Nat)
  : tr.Invariant
    → Communication.Authenticated.receiveAuthenticated.post sender handle msg tr
    → ProtocolEvent.EventInv.Invariant tr ({sender, receiver, msg:={payload:=msg}}: single_message_receive_event)
    := by
        intro h receiveAuthenticatedPost
        simp [ProtocolEvent.EventInv.Invariant]
        simp[Communication.Authenticated.receiveAuthenticated.post] at receiveAuthenticatedPost
        constructor
        . grind
        unfold Trace.EventLogged
        obtain ⟨ pub, ⟨ receiver', sent ⟩ | comp ⟩ := receiveAuthenticatedPost
        . have auth_sent_imp_send_event := Communication.Authenticated.authenticatedMessageSentAt_imp_CommunicationInvariants sender receiver' msg handle tr h
          let inv := auth_sent_imp_send_event (by grind)
          simp[Communication.Authenticated.CommunicationInvariants.authenticated] at inv
          grind[Trace.EventLogged.mono, Communication.Authenticated.participantCompromised.mono]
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
      have : single_message_state.Invariant.Invariant receiver state tr := by
        simp[PersistentLocalState.LocalStateInv.Invariant]
        rename_i h_r
        let recv_event_inv := Trace.eventInv_of_eventLogged ev tr h h_r
        simp[ProtocolEvent.EventInv.Invariant] at recv_event_inv
        grind[Trace.EventLogged.mono, Communication.Authenticated.participantCompromised.mono]
      step with ⟨ ⟩ by grind
      grind


end Proofs

section Reachability

variable [HasTraceInvariant]

-- Future work: the following section is boilerplate that could be meta-programmed
section

-- Trace.invariant_of_reachable.Part.mk requires postcondition to be (fun _ _ => True)
public instance: Trace.invariant_of_reachable.Part prepare_message.transitionSystem := .mk (fun (sender, receiver) => prepare_message.proof sender receiver)
public instance: Trace.invariant_of_reachable.Part send_message.transitionSystem := .mk (fun (sender, receiver, s_id) => send_message.proof sender receiver s_id)
public instance: Trace.invariant_of_reachable.Part receive_message.transitionSystem := .mk (fun (sender, receiver, s_id) => receive_message.proof sender receiver s_id)

end

#combine into Trace.invariant_of_reachable from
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
