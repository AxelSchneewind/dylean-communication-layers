module

public import DY.Trace
public import DY.Bytes
import DY.Meta.Step

public import DyleanExtensions.Manipulation

public import DY.Actions.ProtocolEvent
import all DY.Actions.ProtocolEvent

namespace DY.ProtocolEvent

public
abbrev logEvent.reachability
  {EventT}
  [ExecTraceTypes]
  [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT EventT)]
  : ReachabilityConfig := ReachabilityConfig.make (fun (x: EventT) => logEvent x)



end DY.ProtocolEvent
