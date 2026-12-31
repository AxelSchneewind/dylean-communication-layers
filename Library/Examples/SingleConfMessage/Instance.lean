module

public import Library.Examples.SingleConfMessage.Specification
public import Library.Examples.SingleConfMessage.Proof

namespace DY.Example.SingleConfMessage

-- Future work: the following section could avoid a lot of repetition
public section

#combine +toplevel into Bytes, Bytes.length, Bytes.AttackerKnows from
  Random,
  Literal,
  Concat,

instance: HasExecBytes where

#combine +toplevel into
  ExecTrace,
  Trace.BaseAttackerKnows,
from
  Network,
  Communication.Confidential,
  Communication.Confidential.Compromise,
  Communication.Confidential.AttackerLearns,
  Random,
  ProtocolEvent single_message_send_event,
  ProtocolEvent single_message_receive_event,
  PersistentLocalState.CompromisableState single_message_send_state,
  PersistentLocalState.CompromisableState single_message_receive_state


instance: HasExecTrace where

public
instance : Repr Bytes where
  reprPrec entry _ :=
    match entry.view? Random.BytesPart.Functor with
    | some r => "Random(" ++ repr r.timestamp ++ ")"
    | _ => match entry.view? Literal.BytesPart.Functor with
          | some l => "Literal(" ++ (repr l.id) ++ ")"
          | _ => "unknown bytes type"


public
instance /-[Repr Communication.TracePart.Exec]-/ : Repr ExecTrace.Entry where
  reprPrec entry _ := match entry with
    | ⟨ 0, s ⟩ => "network: " ++ (repr s.msg)
    -- how to used the (Repr ExecEntryT)-Instance from communication here?
    | ⟨ 1, e ⟩ => "communication (" ++ e.sender ++ " → " ++ e.receiver ++ "): " ++ (repr e.payload)
    | ⟨ 2, c ⟩ => "compromised " ++ repr c.participant
    | ⟨ 3, _ ⟩ => "attacker learns from compromised communication"
    | ⟨ 4, r ⟩ => "random: " ++ (repr r.length) ++ "B sampled"
    | ⟨ 5, {ev} ⟩ => "send event " ++ ev.sender ++ ": " ++ (repr ev.msg.payload)
    | ⟨ 6, {ev} ⟩ => "recv event " ++ ev.receiver ++ ": " ++ (repr ev.msg.payload)
    | ⟨ 7, st ⟩ => "send_state " ++
        match st with
        | ⟨ 0, ⟨ 0, {st} ⟩  ⟩ => st.participant ++ ": " ++ (repr st.state.msg.payload) ++ " to " ++ st.state.receiver
        | ⟨ 1, ⟨ 0, ⟨ 0, {ev:={state}} ⟩  ⟩  ⟩ => "corrupted " ++ state.participant ++ ": " ++ (repr state.state.msg.payload) ++ " to " ++ state.state.receiver
    | ⟨ 8, st ⟩ => "receive_state " ++
        match st with
        | ⟨ 0, ⟨ 0, {st} ⟩  ⟩ => st.participant ++ ": " ++ (repr st.state.msg.payload)
        | ⟨ 1, ⟨ 0, ⟨ 0, {ev:={state}} ⟩  ⟩  ⟩ => "corrupted " ++ state.participant ++ ": " ++ (repr state.state.msg.payload)

def reprHelper [Repr ExecTrace.Entry] : ExecTrace → Std.Format
  | tr  => (tr.toArray.map repr).foldl (fun x y => x ++ "\n" ++ y) ""

public
instance [Repr ExecTrace.Entry] : Repr ExecTrace where
  reprPrec trace _ := reprHelper trace

class HasRepr extends HasExecTrace where
  [entry : Repr ExecTrace.Entry]
  [trace : Repr ExecTrace]

attribute [reducible, scoped instance] HasRepr.entry
attribute [reducible, scoped instance] HasRepr.trace

instance : HasRepr where

#combine +toplevel into
  ProofTrace,
from
  Network,
  Communication.Confidential,
  Communication.Confidential.Compromise,
  Communication.Confidential.AttackerLearns,
  Random,
  ProtocolEvent single_message_send_event,
  ProtocolEvent single_message_receive_event,
  PersistentLocalState.CompromisableState single_message_send_state,
  PersistentLocalState.CompromisableState single_message_receive_state,

instance: HasProofTrace where

#combine +toplevel into Bytes.Invariants, Bytes.Invariants.Lawful from
  Random,
  Literal,
  Concat,

instance: HasBytesInvariants where

#combine +toplevel into
  Trace.Invariant,
  Trace.publishable_of_baseAttackerKnows,
from
  Network,
  Communication.Confidential,
  Communication.Confidential.Compromise,
  Communication.Confidential.AttackerLearns,
  Random,
  ProtocolEvent single_message_send_event,
  ProtocolEvent single_message_receive_event,
  PersistentLocalState.CompromisableState single_message_send_state,
  PersistentLocalState.CompromisableState single_message_receive_state

#combine +toplevel into Bytes.publishable_of_attackerKnows from
  Random,
  Literal,
  Concat,

instance: HasTraceInvariant where

end

end DY.Example.SingleConfMessage
