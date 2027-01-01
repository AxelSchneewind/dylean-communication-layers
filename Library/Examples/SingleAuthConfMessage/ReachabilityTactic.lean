module

import Lean
import DY.Trace.Reachability

open Lean

/--
  created using DeepSeek V4.1
-/
macro "reachability_step" res:ident f:ident inp:term : tactic => do
  let ts := mkIdent (f.getId ++ `transitionSystem)
  let ts_pr := mkIdent (f.getId ++ `preservesReachability)
  `(tactic| (
    apply DY.Traceful.PreservesReachabilityFrom.bind
    . try apply $ts_pr _ $inp
      try apply DY.TransitionSystem.preservesReachability_step ($ts) _ $inp
      done
    · assumption
    · assumption
    intro $res tr h_post h_tr h_le
  ))
