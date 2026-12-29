module

public import DY.Trace
public import DY.Bytes
import DY.Meta.Step

public import DyleanExtensions.Manipulation

public import DY.Actions.ProtocolEvent
import all DY.Actions.ProtocolEvent

namespace DY.ProtocolEvent

instance
  (Event : Type)
  [DecidableEq Event]
  (a b : ProtocolEvent.TracePart.Exec Event)
: Decidable (Eq a b) where
  decide := decide (Eq a.ev b.ev)
  reflects_decide := by grind[ProtocolEvent.TracePart.Exec]

end DY.ProtocolEvent
