module

import DY.Meta
public import Library.Communication
public import Library.Examples.SingleAuthConfMessage.Specification
import all Library.Examples.SingleAuthConfMessage.Specification

import DY.Trace.Manipulation

namespace DY.Example.SingleAuthConfMessage

open DY.Comparse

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

public section Bytes.Invariants.Def

variable [HasProofTrace]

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
      (Communication.AuthenticatedConfidential.ConfidentialPreparedCommunicationLabel receiver).join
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
  : (single_message_label sender receiver msg).CanFlow (Communication.AuthenticatedConfidential.ConfidentialPreparedCommunicationLabel receiver) tr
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

-- an upper bound on the message label
instance : Communication.AuthenticatedConfidential.CommunicationInvariants where
  authenticatedConfidential tr sender receiver bytes :=
      bytes.Invariant tr ∧ bytes.WellFormed tr ∧
      (single_message_label sender receiver {payload:=bytes}).CanFlow (bytes.label tr) tr.erase ∧
      (bytes.label tr).CanFlow (single_message_receive_state_label receiver {payload:=bytes}) tr.erase
  authenticatedConfidential_mono := by
    intro tr1 tr2 sender receiver payload h_le
    intro h
    have : Bytes.WellFormed payload tr1 := by grind
    grind[Bytes.label.mono, Label.CanFlow.mono]


-- State Invariants
instance single_message_send_state.Invariant : PersistentLocalState.CompromisableLocalStateInv single_message_send_state where
    Invariant me st tr :=
        Bytes.Invariant st.msg.payload tr ∧
        (st.msg.payload.label tr = single_message_label me st.receiver st.msg)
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
        (msg.payload.Publishable tr ∨
        IsWellFormed (Bytes.KnowableBy (single_message_receive_state_label me msg)) st tr)
    invariant_mono := by grind[Bytes.Publishable.mono_fast, Trace.EventLogged.mono, Communication.AuthenticatedConfidential.participantAuthenticationCompromised.mono]
    knowableBy_of_invariant me st tr := by
      intro inv
      simp [single_message_receive_state.IsWellFormed_eq]
      simp [single_message_receive_state.IsWellFormed_eq] at inv
      have : st.msg.payload.KnowableBy (PersistentLocalState.label me st) tr := by
        simp_all[Bytes.KnowableBy, single_message_receive_state_label]
        constructor
        . grind
        . grind[single_message_receive_state, Label.canFlow_trans]
      grind
      done


-- Event Invariants
instance single_message_send_event.Invariant : ProtocolEvent.EventInv (single_message_send_event) where
  Invariant tr ev :=
    (Bytes.KnowableBy (single_message_label ev.sender ev.receiver ev.msg) ev.msg.payload tr)

instance single_message_receive_event.Invariant : ProtocolEvent.EventInv (single_message_receive_event) where
  Invariant tr ev := (
      -- confidentiality
        ev.msg.payload.Publishable tr -- if authentication was compromised we might have gotten a publishable message
        ∨ ev.msg.payload.KnowableBy (single_message_receive_state_label ev.receiver ev.msg) tr
      ) ∧ (
      -- authentication
        tr.erase.EventLogged ({ sender:=ev.sender, receiver:=ev.receiver, msg:=ev.msg } : single_message_send_event )
        ∨ Communication.AuthenticatedConfidential.participantAuthenticationCompromised tr.erase ev.sender
      )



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

end Trace.Invariant

-- Future work: the following section is boilerplate that could be meta-programmed
public section Trace.InvariantConfig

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
  [attThm: Bytes.AttackerKnows.Def]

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
    -- Communication.sendAuthenticatedConfidential
    hoist; step_intro
    have : st = ({receiver, msg:={payload:=msg}}: single_message_send_state) := by
      -- maybe annotate single_message{_state} with @[grind]
      grind[single_message, single_message_send_state]
    have st_inv : single_message_send_state.Invariant.Invariant sender st tr := by assumption
    simp[PersistentLocalState.LocalStateInv.Invariant] at st_inv
    have i : msg.Invariant tr := by grind
    have l : (msg.label tr) = (single_message_label sender receiver {payload:=msg}) := by grind
    have c : Communication.AuthenticatedConfidential.CommunicationInvariants.authenticatedConfidential tr sender receiver msg := by
      -- does not work with grind only?
      simp[Communication.AuthenticatedConfidential.CommunicationInvariants.authenticatedConfidential]
      refine ⟨ ?_,?_,?_,?_ ⟩
      . grind
      . grind
      . grind
      . rw[l]
        simp[single_message_receive_state_label]
        apply single_message_label_canflow_receive_state
        done
    mark_non_monotone st_inv
    -- sendAuthenticatedConfidential
    step with ⟨ ⟩ by
      refine ⟨?_, ?_⟩
      . simp[Bytes.KnowableBy]
        constructor
        . grind
        rw[l]
        apply Label.canFlow_trans _ (Communication.AuthenticatedConfidential.ConfidentialPreparedCommunicationLabel receiver) _ _
        . apply single_message_label_canflow_communication_label
        . apply Communication.AuthenticatedConfidential.ConfidentialPreparedCommunicationLabel_canflow_ConfidentialCommunicationLabel
      . grind
    trivial

theorem receiveAuthenticatedConfidentialPost_implies_receive_event_invariant
  [Trace.Invariant.Def]
  [Trace.Invariant has% Communication.AuthenticatedConfidential.Compromise]
  [Trace.Invariant has% Communication.AuthenticatedConfidential]
  (sender receiver : Participant) (handle: Nat)
  (tr : ProofTrace) (msg: Bytes)
  : tr.Invariant
    → msg.Invariant tr
    → (¬ msg.Publishable tr
        → ¬ Communication.AuthenticatedConfidential.participantConfidentialityCompromised tr.erase receiver
        → ¬ Communication.AuthenticatedConfidential.participantAuthenticationCompromised tr.erase sender
        → Communication.AuthenticatedConfidential.CommunicationInvariants.authenticatedConfidential tr sender receiver msg
      )
    → (¬ Communication.AuthenticatedConfidential.participantAuthenticationCompromised tr.erase sender
        → Communication.AuthenticatedConfidential.authenticatedConfidentialMessageSentAt tr.erase sender receiver msg handle
      )
    → single_message_receive_event.Invariant.Invariant tr {sender, receiver, msg:={payload:=msg}}
    := by
        intro h bytes_inv conf auth
        simp[ProtocolEvent.EventInv.Invariant]
        sorry
        -- -- simp at conf
        -- by_cases pub : msg.Publishable tr
        -- . left; trivial
        -- . let conf := conf pub
        --   simp[Communication.AuthenticatedConfidential.CommunicationInvariants.authenticatedConfidential] at conf
        --   right;
        --   constructor
        --   . grind
        --     -- cannot be proven? Adjust event invariant?
        --   . sorry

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
        . grind[Communication.AuthenticatedConfidential.receiveAuthenticatedConfidential.post]
        . assumption
      -- PersistentLocalState.storeLocalState
      hoist; step_intro
      have : single_message_receive_state.Invariant.Invariant receiver state tr := by
        simp[PersistentLocalState.LocalStateInv.Invariant]
        let ⟨ i, recv_event_inv ⟩ := Trace.eventInv_of_eventLogged ev tr h (by assumption)
        simp[ProtocolEvent.EventInv.Invariant] at recv_event_inv
        grind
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
  Communication.AuthenticatedConfidential,
  prepare_message,
  send_message,
  receive_message,

end Reachability

end DY.Example.SingleAuthConfMessage
