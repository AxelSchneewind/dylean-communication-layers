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


public
theorem Traceful.PreservesReachabilityFrom_failure
  (config: ReachabilityConfig)
  (tr: ExecTrace)
  (post: Unit → ExecTrace → Prop)
  : tr.Reachable config →
    post () tr →
    (failure: Traceful Unit).PreservesReachabilityFrom config post tr
:= by
  simp only [Traceful.PreservesReachabilityFrom, Traceful.run_failure]
  grind

public
theorem Traceful.PreservesReachabilityFrom_guard
  (config: ReachabilityConfig)
  (prop : Prop) [Decidable prop]
  (tr: ExecTrace)
  (post: Unit → ExecTrace → Prop)
  : tr.Reachable config →
    post () tr →
    (guard prop: Traceful Unit).PreservesReachabilityFrom config post tr
:= by
  by_cases p: prop
  . simp[p, guard]
    apply Traceful.PreservesReachabilityFrom_pure
  . simp[p,guard]
    apply Traceful.PreservesReachabilityFrom_failure
  done


-- what to define here?
public
theorem guard_preservesReachability
  (config: ReachabilityConfig)
  (prop : Prop) [Decidable prop]
  : (guard prop : Traceful Unit).PreservesReachability config (fun _ => prop) (fun _ _tr => True)
:= by
  intro tr h_reach h_pre
  by_cases p:prop
  . simp[p, guard]
    apply Traceful.PreservesReachabilityFrom_pure
    . assumption
    . trivial
  . simp[p,guard]
    apply Traceful.PreservesReachabilityFrom_failure
    . assumption
    . trivial
  done


end DY
