module

import DY.Meta
public import Library.Communication
public import Library.Examples.SingleAuthConfMessage.Specification
import all Library.Examples.SingleAuthConfMessage.Specification

import DY.Trace.Manipulation

namespace DY.Example.SingleAuthConfMessage

open DY.Comparse
open DY.Communication.AuthenticatedConfidential

-- Future work: the following section is boilerplate that could be meta-programmed
public section ProofTraceConfig

class HasProofTrace extends HasExecTrace where
  [traceProof: ProofTrace.Def]
  [traceProof0: ProofTrace has% Network]
  [traceProof1: ProofTrace has% Communication.AuthenticatedConfidential]
  [traceProof2: ProofTrace has% Communication.AuthenticatedConfidential.Compromise]
  [traceProof3: ProofTrace has% Random]
  [traceProof4: ProofTrace has% ProtocolEvent single_message_send_event]
  [traceProof5: ProofTrace has% ProtocolEvent single_message_receive_event]
  [traceProof6: ProofTrace has% PersistentLocalState.CompromisableState single_message_send_state]
  [traceProof8: ProofTrace has% PersistentLocalState.CompromisableState single_message_receive_state]

attribute [reducible, scoped instance] HasProofTrace.traceProof
attribute [reducible, scoped instance] HasProofTrace.traceProof0
attribute [reducible, scoped instance] HasProofTrace.traceProof1
attribute [reducible, scoped instance] HasProofTrace.traceProof2
attribute [reducible, scoped instance] HasProofTrace.traceProof3
attribute [reducible, scoped instance] HasProofTrace.traceProof4
attribute [reducible, scoped instance] HasProofTrace.traceProof5
attribute [reducible, scoped instance] HasProofTrace.traceProof6
attribute [reducible, scoped instance] HasProofTrace.traceProof8

end ProofTraceConfig

public section BytesInvariants

variable [HasProofTrace]

end BytesInvariants

-- Future work: the following section is boilerplate that could be meta-programmed
public section BytesInvariantsConfig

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

end BytesInvariantsConfig

public section TraceInvariant

variable [HasBytesInvariants]


section Labels

variable [ExecTrace.Def]

public
def single_message_send_state_label
  [ExecTrace has% PersistentLocalState.Compromise single_message_send_state]
  (sender receiver : Participant) (msg : single_message) : Label := PersistentLocalState.label sender ({receiver, msg}: single_message_send_state)

public
def single_message_receive_state_label
  [ExecTrace has% PersistentLocalState.Compromise single_message_receive_state]
  (receiver : Participant) (msg : single_message) : Label := PersistentLocalState.label receiver ({msg}: single_message_receive_state)

variable
  [ExecTrace has% Communication.AuthenticatedConfidential]
  [ExecTrace has% Communication.AuthenticatedConfidential.Compromise]
  [ExecTrace has% PersistentLocalState.Compromise single_message_send_state]
  [ExecTrace has% PersistentLocalState.Compromise single_message_receive_state]

public
abbrev single_message_state_label (sender receiver: Participant) (msg : single_message) : Label :=
    (single_message_send_state_label sender receiver msg).join
    (single_message_receive_state_label receiver msg)

public
abbrev single_message_label
  (sender receiver : Participant) (msg : single_message) : Label :=
      (ConfidentialPreparedCommunicationLabel receiver).join
      (single_message_state_label sender receiver msg)

public
theorem single_message_label_canflow_send_state
  : (single_message_label sender receiver msg).CanFlow (PersistentLocalState.label sender ({receiver, msg}:single_message_send_state)) tr
  := by
    simp[Label.CanFlow, single_message_label, single_message_state_label, single_message_send_state_label]
    grind

public
theorem single_message_label_canflow_receive_state
  : (single_message_label sender receiver msg).CanFlow (PersistentLocalState.label receiver ({msg}:single_message_receive_state)) tr
  := by
    simp[Label.CanFlow, single_message_label, single_message_state_label, single_message_receive_state_label]
    grind

public
theorem single_message_label_canflow_communication_label
  : (single_message_label sender receiver msg).CanFlow (ConfidentialPreparedCommunicationLabel receiver) tr
  := by
    simp[single_message_label, single_message_state_label, single_message_receive_state_label]
    grind

public
theorem single_message_label_canflow_PersistentLocalState_label_sender
  (sender receiver : Participant)  (msg : single_message) (tr : ExecTrace)
  : (single_message_label sender receiver msg).CanFlow (PersistentLocalState.label sender ({receiver, msg}:single_message_send_state)) tr
  := by
    simp[Label.CanFlow, single_message_label, single_message_state_label, single_message_send_state_label]
    grind

public
theorem single_message_label_canflow_PersistentLocalState_label_receiver
  (sender receiver : Participant) (msg : single_message) (tr : ExecTrace)
  : (single_message_label sender receiver msg).CanFlow (PersistentLocalState.label receiver ({msg}:single_message_receive_state)) tr
  := by
    simp[Label.CanFlow, single_message_label, single_message_state_label, single_message_receive_state_label]
    grind

public
theorem single_message_label_canflow_PersistentLocalState_label
  (sender receiver : Participant) (msg : single_message) (tr : ExecTrace)
  : (single_message_label sender receiver msg).CanFlow (PersistentLocalState.label sender ({receiver, msg}:single_message_send_state)) tr
    ∧ (single_message_label sender receiver msg).CanFlow (PersistentLocalState.label receiver ({msg}:single_message_receive_state)) tr
  := by
    grind[single_message_label_canflow_PersistentLocalState_label_sender, single_message_label_canflow_PersistentLocalState_label_receiver]

end Labels

instance : CommunicationInvariants where
  authenticated tr sender receiver bytes :=
      Trace.EventLogged ({sender, receiver, msg:={payload:=bytes}} : single_message_send_event) tr.erase
  authenticated_mono := by grind

  -- an upper bound on the message label
  confidential tr sender receiver bytes :=
      bytes.Invariant tr ∧ bytes.WellFormed tr ∧
      (single_message_label sender receiver {payload:=bytes}).CanFlow (bytes.label tr) tr.erase ∧
      (bytes.label tr).CanFlow (single_message_receive_state_label receiver {payload:=bytes}) tr.erase
  confidential_mono := by grind


-- State Invariants
instance single_message_send_state.Invariant : PersistentLocalState.CompromisableLocalStateInv single_message_send_state where
    Invariant me st tr :=
        Bytes.Invariant st.msg.payload tr ∧
        (st.msg.payload.label tr = single_message_label me st.receiver st.msg) ∧
        Trace.EventLogged ({sender:=me, receiver:=st.receiver, msg:=st.msg} : single_message_send_event) tr.erase
    invariant_mono := by
      intro p st tr1 tr2 h_le pre
      grind
    knowableBy_of_invariant me st tr := by
      intro inv
      simp [single_message_send_state.IsWellFormed_eq]
      have : (single_message_label me st.receiver st.msg).CanFlow (PersistentLocalState.label me st) tr.erase := by
        grind[single_message_send_state, single_message_label_canflow_PersistentLocalState_label]
      grind[single_message_label_canflow_PersistentLocalState_label, Label.canFlow_trans]
      done

instance single_message_receive_state.Invariant : PersistentLocalState.CompromisableLocalStateInv single_message_receive_state where
    Invariant me st tr := let msg := st.msg
        (Bytes.KnowableBy (single_message_receive_state_label me msg) st.msg.payload tr)
        -- (msg.payload.Publishable tr ∨
        -- IsWellFormed (Bytes.KnowableBy (single_message_receive_state_label me msg)) st tr)
    invariant_mono := by grind[Bytes.Publishable.mono_fast, Trace.EventLogged.mono, participantAuthenticationCompromised.mono]
    knowableBy_of_invariant me st tr := by
      intro inv
      simp [single_message_receive_state.IsWellFormed_eq]
      simp [single_message_receive_state.IsWellFormed_eq] at inv
      have : st.msg.payload.KnowableBy (PersistentLocalState.label me st) tr := by
        simp_all[Bytes.KnowableBy, single_message_receive_state_label]
        -- constructor
        -- . grind
        -- . grind[single_message_receive_state, Label.canFlow_trans]
      grind
      done


-- Event Invariants
instance single_message_send_event.Invariant : ProtocolEvent.EventInv (single_message_send_event) where
  Invariant tr ev :=
    ev.msg.payload.Invariant tr ∧
    ev.msg.payload.label tr = single_message_label ev.sender ev.receiver ev.msg

instance single_message_receive_event.Invariant : ProtocolEvent.EventInv (single_message_receive_event) where
  Invariant tr ev :=
      (ev.msg.payload.KnowableBy (single_message_receive_state_label ev.receiver ev.msg) tr) ∧
      (
      -- authentication
        tr.erase.EventLogged ({ sender:=ev.sender, receiver:=ev.receiver, msg:=ev.msg } : single_message_send_event )
        ∨ participantAuthenticationCompromised tr.erase ev.sender
      )


theorem receiveAuthenticatedConfidentialPost_implies_receive_event_invariant
  [Trace.Invariant.Def]
  [Trace.Invariant has% Communication.AuthenticatedConfidential.Compromise]
  [Trace.Invariant has% Communication.AuthenticatedConfidential]
  (sender receiver : Participant) (handle: Nat)
  (tr : ProofTrace) (msg: Bytes) :
  tr.Invariant
  → msg.Invariant tr
  → receiveAuthenticatedConfidential.post sender receiver handle msg tr
  → single_message_receive_event.Invariant.Invariant tr {sender, receiver, msg:={payload:=msg}}
:= by
  intro h bytes_inv post
  simp[ProtocolEvent.EventInv.Invariant]
  simp[receiveAuthenticatedConfidential.post] at post
  obtain ⟨ inv, valid | from_attacker ⟩ := post
  . simp[CommunicationInvariants.confidential, CommunicationInvariants.authenticated] at valid
    constructor
    . grind
    . left
      grind
  . --
    constructor
    grind
    by_cases comp: ¬ authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver msg handle
    .  constructor
      grind
      grind
    . constructor
      grind
      right
      have : authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver msg handle → participantAuthenticationCompromised tr.erase sender := by sorry
      grind
  . grind

theorem receiveAuthenticatedConfidentialPost_implies_receive_state_invariant
  [Trace.Invariant.Def]
  [Trace.Invariant has% Communication.AuthenticatedConfidential.Compromise]
  [Trace.Invariant has% Communication.AuthenticatedConfidential]
  (sender receiver : Participant) (handle: Nat)
  (tr : ProofTrace) (msg: Bytes) :
  tr.Invariant
  → msg.Invariant tr
  → receiveAuthenticatedConfidential.post sender receiver handle msg tr
  → single_message_receive_state.Invariant.Invariant sender {msg:={payload:=msg}} tr
:= by
  intro h bytes_inv post
  simp[PersistentLocalState.LocalStateInv.Invariant]
  simp[receiveAuthenticatedConfidential.post] at post
  obtain ⟨inv, auth, conf⟩ := post
  . -- confidentiality
    by_cases comp: ¬ authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver msg handle
    . let auth := auth comp
      simp[CommunicationInvariants.authenticated] at auth
      grind
    . constructor
      grind
      right
      have : authenticatedConfidentialMessageSentByAttackerAt tr.erase sender receiver msg handle → participantAuthenticationCompromised tr.erase sender := by sorry
      grind


theorem sendAuthenticatedConfidentialPre_of_send_state_invariant
  [Trace.Invariant.Def]
  (sender receiver : Participant)
  (tr : ProofTrace) (msg: Bytes) :
  tr.Invariant
  → single_message_send_state.Invariant.Invariant sender {receiver, msg:={payload:=msg}} tr
  → sendAuthenticatedConfidential.pre sender receiver msg tr
:= by
  intro h pre
  simp[PersistentLocalState.LocalStateInv.Invariant] at pre
  simp[sendAuthenticatedConfidential.pre]
  refine ⟨?_, ?_, ?_⟩
  . grind
  . simp[CommunicationInvariants.authenticated]
    grind
  . simp[CommunicationInvariants.confidential]
    grind



-- monotonicity
theorem single_message_send_state_inv_imp_Invariant
  (tr : ProofTrace) (participant: Participant) (st: single_message_send_state)
  : PersistentLocalState.LocalStateInv.Invariant participant st tr → st.msg.payload.Invariant tr
:= by
  simp [PersistentLocalState.LocalStateInv.Invariant]
  intro pre
  grind

grind_pattern [grind_mono] single_message_send_state_inv_imp_Invariant => PersistentLocalState.LocalStateInv.Invariant participant st tr

theorem single_message_send_event_inv_imp_Invariant
  (tr : ProofTrace) (st: single_message_send_event)
  : ProtocolEvent.EventInv.Invariant tr st → st.msg.payload.Invariant tr
:= by
  simp [ProtocolEvent.EventInv.Invariant]
  intro pre
  grind

grind_pattern [grind_mono] single_message_send_event_inv_imp_Invariant => ProtocolEvent.EventInv.Invariant tr st

theorem single_message_receive_event_inv_imp_Invariant
  (tr : ProofTrace) (st: single_message_receive_event)
  : ProtocolEvent.EventInv.Invariant tr st → st.msg.payload.Invariant tr
:= by simp [ProtocolEvent.EventInv.Invariant]; grind

grind_pattern [grind_mono] single_message_receive_event_inv_imp_Invariant => ProtocolEvent.EventInv.Invariant tr st

end TraceInvariant

-- Future work: the following section is boilerplate that could be meta-programmed
public section TraceInvariantConfig

class HasTraceInvariant extends HasBytesInvariants where
  [traceInv: Trace.Invariant.Def]
  [traceInv0: Trace.Invariant has% Network]
  [traceInv1: Trace.Invariant has% Communication.AuthenticatedConfidential]
  [traceInv2: Trace.Invariant has% Communication.AuthenticatedConfidential.Compromise]
  [traceInv3: Trace.Invariant has% Random]
  [traceInv4: Trace.Invariant has% ProtocolEvent single_message_send_event]
  [traceInv5: Trace.Invariant has% ProtocolEvent single_message_receive_event]
  [traceInv6: Trace.Invariant has% PersistentLocalState.CompromisableState single_message_send_state]
  [traceInv7: Trace.Invariant has% PersistentLocalState.CompromisableState single_message_receive_state]
  [attBaseThm: Trace.publishable_of_baseAttackerKnows.Proof]
  [attThm: Bytes.publishable_of_attackerKnows.Proof]

attribute [reducible, scoped instance] HasTraceInvariant.traceInv
attribute [           scoped instance] HasTraceInvariant.traceInv0
attribute [           scoped instance] HasTraceInvariant.traceInv1
attribute [           scoped instance] HasTraceInvariant.traceInv2
attribute [           scoped instance] HasTraceInvariant.traceInv3
attribute [           scoped instance] HasTraceInvariant.traceInv4
attribute [           scoped instance] HasTraceInvariant.traceInv5
attribute [           scoped instance] HasTraceInvariant.traceInv6
attribute [           scoped instance] HasTraceInvariant.traceInv7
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

      unfold Triple
      intro tr pre inv
      mark_non_monotone inv

      -- Random.genRand
      have n := tr.length
      step with ⟨ fun b => single_message_label sender receiver {payload:=b}, Usage.nothing ⟩ by
        grind
      -- ProtocolEvent.logEvent
      step_intro
      hoist; step_intro
      step by
        simp [ProtocolEvent.EventInv.Invariant]
        grind
      -- PersistentLocalState.storeLocalState
      step by
        simp only [PersistentLocalState.LocalStateInv.Invariant]
        repeat apply And.intro; grind
        grind
      trivial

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
    -- sendAuthenticatedConfidential
    hoist; step_intro
    -- sendAuthenticatedConfidential
    step with ⟨ ⟩ by
      apply sendAuthenticatedConfidentialPre_of_send_state_invariant
      . grind
      . have : st = ({receiver, msg:={payload:=msg}}: single_message_send_state) := by
          -- maybe annotate single_message{_state} with @[grind]
          grind[single_message, single_message_send_state]
        grind
    trivial

@[instance]
theorem receive_message.proof
  (sender receiver : Participant) (msg_id: Nat)
  : HoareTriple
    (receive_message sender receiver msg_id)
    (fun _ => True)
    (fun _h _tr => True)
  := by
      apply HoareTriple.mk
      unfold receive_message
      -- Communication.receiveAuthenticatedConfidential
      step with ⟨ ⟩
      -- TODO: use other tactic to get postcondition
      rename_i post
      mark_non_monotone post
      step_intro
      -- ProtocolEvent.logEvent
      hoist; step_intro
      step with ⟨ ⟩ by
        apply receiveAuthenticatedConfidentialPost_implies_receive_event_invariant _ _ msg_id
        . assumption
        . grind[receiveAuthenticatedConfidential.post]
        . assumption
      -- PersistentLocalState.storeLocalState
      hoist; step_intro
      have : single_message_receive_state.Invariant.Invariant receiver state tr := by
        simp[PersistentLocalState.LocalStateInv.Invariant]
        let ⟨ i, recv_event_inv ⟩ := Trace.eventInv_of_eventLogged ev tr h (by assumption)
        simp[ProtocolEvent.EventInv.Invariant] at recv_event_inv
        cases recv_event_inv
        . -- right
          let sev : single_message_send_event := { sender := ev.sender, receiver := ev.receiver, msg := ev.msg }
          let ⟨ j, send_event_inv ⟩ := Trace.eventInv_of_eventLogged sev tr h (by grind)
          simp[ProtocolEvent.EventInv.Invariant] at send_event_inv
          -- simp[single_message_receive_state.IsWellFormed_eq]
          constructor
          . grind
          . --
            have : sev.msg.payload.label tr = single_message_label sev.sender sev.receiver sev.msg := by grind
            rw[this]
            apply single_message_label_canflow_receive_state
            done
        . -- right
          let sev : single_message_send_event := { sender := ev.sender, receiver := ev.receiver, msg := ev.msg }
          -- simp[single_message_receive_state.IsWellFormed_eq]
          constructor
          . grind
          .
            done
        done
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
  Random,
  Communication.AuthenticatedConfidential,
  prepare_message,
  send_message,
  receive_message,

end Reachability

end DY.Example.SingleAuthConfMessage
