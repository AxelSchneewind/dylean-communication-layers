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
def reachability
  (StateT: Type)
  [ExecTraceTypes] [ExecTraceTypes.Has (State.ExecEntryT StateT)]
 : ReachabilityConfig where
  Input := StateT
  PreCond _ _ := True
  step s := ⟨ _, storeGlobalState s ⟩

public
theorem storeGlobalState.preservesReachability
  {StateT: Type}
  [ExecTraceTypes] [ExecTraceTypes.Has (State.ExecEntryT StateT)]
  (state: StateT)
  (config : ReachabilityConfig)
  [(reachability StateT).Has config]
  : (storeGlobalState state).PreservesReachability config (fun _tr => True) (fun index tr => tr.at? index = some (PersistentGlobalState.State.ExecEntryT.mk state)) := by
  intro tr h_reach h_pre
  constructor
  . have := Traceful.PreservesReachability_base (reachability StateT) config state tr h_reach (by trivial)
    exact this.1
  . grind[Trace.at?_append]

public
theorem getGlobalState.preservesReachability
  [BytesFunctor]
  {StateT: Type}
  [ExecTraceTypes] [ExecTraceTypes.Has (State.ExecEntryT StateT)]
  (handle: Nat)
  (config : ReachabilityConfig)
  : (getGlobalState (StateT:=StateT) handle).PreservesReachability config
      (fun _tr => True)
      (fun state tr => tr.at? handle = some (PersistentGlobalState.State.ExecEntryT.mk state)) := by
  unfold Traceful.PreservesReachability
  intro tr h_reach h_pre

  apply Traceful.PreservesReachabilityFrom_bind
  . apply getEntry.preservesReachability
  . assumption
  . assumption
  intro state tr h_post h_reach h_le

  apply Traceful.PreservesReachabilityFrom_pure
  . assumption
  . assumption
  done

end Proof

end State

end DY.PersistentGlobalState
