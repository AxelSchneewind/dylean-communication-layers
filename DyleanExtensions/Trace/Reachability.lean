module

public import DY.Trace.Monad
public meta import DY.Meta.CombineMacro

public import DY.Trace.Reachability
import all DY.Trace.Reachability

namespace DY

variable [ExecTraceTypes]

public
theorem Traceful.PreservesReachability_to_Post
  {a: Type}
  {config: ReachabilityConfig}
  {f: Traceful a}
  {pre: ExecTrace → Prop}
  {post: a → ExecTrace → Prop}
  (h: f.PreservesReachability config pre post)
  : pre Trace.empty →
    let result := (f.run Trace.empty);
    (result.fst.map (fun x => post x result.snd.val)).getD (True)
:= by
  simp_all [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom]
  have := h Trace.empty (.Base)
  grind

end DY
