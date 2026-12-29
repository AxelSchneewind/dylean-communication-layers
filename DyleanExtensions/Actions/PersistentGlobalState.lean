module

public import DY.Trace
public import DY.Bytes
public import DY.Actions.PersistentGlobalState
import all DY.Actions.PersistentGlobalState
import DY.Meta.Step

public import DY.Actions.PersistentGlobalState
import all DY.Actions.PersistentGlobalState

import all DyleanExtensions.Manipulation
import all DyleanExtensions.Trace.Reachability

namespace DY.PersistentGlobalState

section State

section Proof

public
def transitionSystem
  (StateT: Type)
  [ExecTrace.Def] [ExecTrace has% State StateT]
 : TransitionSystem where
  Input := StateT
  PreCond _ _ := True
  step s := ⟨ _, storeGlobalState s ⟩

public
theorem storeGlobalState.preservesReachability
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace has% State StateT]
  (state: StateT)
  (config : TransitionSystem)
  [(transitionSystem StateT).Has config]
  : (storeGlobalState state).PreservesReachability config (fun _tr => True) (fun index tr => tr.at? index = some (PersistentGlobalState.State.TracePart.Exec.mk state)) := by
  intro tr h_reach h_pre
  constructor
  . have := TransitionSystem.preservesReachability_step (transitionSystem StateT) config state tr h_reach (by trivial)
    exact this.1
  . grind[Trace.at?_append_length]

public
theorem getGlobalState.preservesReachability
  [Bytes.Def]
  {StateT: Type}
  [ExecTrace.Def] [ExecTrace has% State StateT]
  (handle: Nat)
  (config : TransitionSystem)
  : (getGlobalState (StateT:=StateT) handle).PreservesReachability config
      (fun _tr => True)
      (fun state tr => tr.at? handle = some (PersistentGlobalState.State.TracePart.Exec.mk state)) := by
  unfold Traceful.PreservesReachability
  intro tr h_reach h_pre

  apply Traceful.PreservesReachabilityFrom.bind
  . apply getEntry.preservesReachability
  . assumption
  . assumption
  intro state tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom.pure
  . assumption
  . assumption
  done

end Proof

end State

end DY.PersistentGlobalState
