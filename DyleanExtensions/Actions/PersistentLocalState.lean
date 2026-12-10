module

public import DY.Trace
public import DY.Bytes
public import DY.Actions.PersistentGlobalState
import all DY.Actions.PersistentGlobalState
import DY.Meta.Step

public import DY.Actions.PersistentLocalState
import all DY.Actions.PersistentLocalState

public import DyleanExtensions.Actions.PersistentGlobalState
import all DyleanExtensions.Actions.PersistentGlobalState

import all DyleanExtensions.Manipulation
import all DyleanExtensions.Trace.Reachability

namespace DY.PersistentLocalState

section State

section Proof

public
theorem storeLocalState.preservesReachability
  {StateT: Type}
  [ExecTraceTypes] [ExecTraceTypes.Has (State.ExecEntryT StateT)]
  (participant: Participant) (state: StateT)
  (config : ReachabilityConfig)
  [(PersistentGlobalState.reachability (LocalState StateT)).Has config]
  : (storeLocalState participant state).PreservesReachability config
    (fun _tr => True)
    (fun index tr => tr.at? index = some (PersistentGlobalState.State.ExecEntryT.mk ({ participant, state }: LocalState StateT)))
  := by
  intro tr h_reach h_pre
  constructor
  . have := Traceful.PreservesReachability_base (PersistentGlobalState.reachability (LocalState StateT)) config ({participant, state}) tr h_reach (by trivial)
    exact this.1
  . grind[Trace.at?_append]



public
theorem getLocalState.preservesReachability
  [BytesFunctor]
  {StateT: Type}
  [ExecTraceTypes] [inst: ExecTraceTypes.Has (State.ExecEntryT StateT)]
  (participant: Participant) (handle: Nat)
  (config : ReachabilityConfig)
  : (getLocalState (StateT:=StateT) participant handle).PreservesReachability config
      (fun _tr => True)
      (fun state tr => tr.at? handle = some (PersistentGlobalState.State.ExecEntryT.mk ({ participant, state }: LocalState StateT)))
  := by
    unfold Traceful.PreservesReachability
    intro tr h_reach h_pre

    apply Traceful.PreservesReachabilityFrom_bind
    . apply PersistentGlobalState.getGlobalState.preservesReachability
    . assumption
    . assumption
    intro local_state tr_state h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom_bind
    . apply guard_preservesReachability
    . assumption
    . assumption
    intro _ tr h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom_pure
    . assumption
    . grind[LocalState]
    done

end Proof

end State

end DY.PersistentLocalState
