module

public import Library.Examples.SingleAuthMessage.Specification
public import Library.Examples.SingleAuthMessage.Proof

namespace DY.Example.SingleAuthMessage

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
  Communication.Authenticated,
  Communication.Authenticated.Compromise,
  Random,
  ProtocolEvent single_message_send_event,
  ProtocolEvent single_message_receive_event,
  PersistentLocalState.CompromisableState single_message_state

instance: HasExecTrace where
#combine +toplevel into
  ProofTrace,
from
  Network,
  Communication.Authenticated,
  Communication.Authenticated.Compromise,
  Random,
  ProtocolEvent single_message_send_event,
  ProtocolEvent single_message_receive_event,
  PersistentLocalState.CompromisableState single_message_state,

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
  Communication.Authenticated,
  Communication.Authenticated.Compromise,
  Random,
  ProtocolEvent single_message_send_event,
  ProtocolEvent single_message_receive_event,
  PersistentLocalState.CompromisableState single_message_state,

#combine +toplevel into Bytes.publishable_of_attackerKnows from
  Random,
  Literal,
  Concat,

instance: HasTrace.Invariant where

end

end DY.Example.SingleAuthMessage
