module

public import DY.Trace.Monad
public meta import DY.Meta.CombineMacro

public import DY.Trace.Reachability
import all DY.Trace.Reachability

public import DY.Actions.Random
import all DY.Actions.Random

import DyleanExtensions.Manipulation

namespace DY

variable [ExecTrace.Def]

public
theorem Traceful.PreservesReachability_to_Post
  {a: Type}
  {config: TransitionSystem}
  {f: Traceful a}
  {pre: ExecTrace → Prop}
  {post: a → ExecTrace → Prop}
  (h: f.PreservesReachability config pre post)
  : pre Trace.empty →
    let result := (f.run Trace.empty);
    (result.fst.map (fun x => post x result.snd.val)).getD (True)
:= by
  simp_all [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom]
  have := h Trace.empty (.base)
  grind


public
theorem Traceful.PreservesReachabilityFrom_failure
  (config: TransitionSystem)
  (tr: ExecTrace)
  (post: Unit → ExecTrace → Prop)
  : tr.Reachable config →
    (failure: Traceful Unit).PreservesReachabilityFrom config post tr
:= by
  simp only [Traceful.PreservesReachabilityFrom, Traceful.run_failure]
  grind

public
theorem Traceful.PreservesReachabilityFrom_guard
  (config: TransitionSystem)
  (prop : Prop) [Decidable prop]
  (tr: ExecTrace)
  -- (post: Unit → ExecTrace → Prop)
  : tr.Reachable config →
    (guard prop: Traceful Unit).PreservesReachabilityFrom config (fun _ _ => prop) tr
:= by
  by_cases p: prop
  . simp[p, guard]
    intro r
    apply Traceful.PreservesReachabilityFrom.pure
    . assumption
    . trivial
  . simp[p,guard]
    intro a
    apply Traceful.PreservesReachabilityFrom_failure
    . assumption
  done


public
theorem guard_preservesReachability
  (config: TransitionSystem)
  (prop : Prop) [Decidable prop]
  : (guard prop : Traceful Unit).PreservesReachability config (fun _ => True) (fun _ _tr => prop)
:= by
  intro tr h_reach h_pre
  apply Traceful.PreservesReachabilityFrom_guard
  assumption
  done


end DY
