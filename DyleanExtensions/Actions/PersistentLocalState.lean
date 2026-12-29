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
theorem getLocalState.preservesReachability
  [Bytes.Def]
  {StateT: Type}
  [ExecTrace.Def] [inst: ExecTrace has% State StateT]
  (participant: Participant) (handle: Nat)
  (config : TransitionSystem)
  : (getLocalState (StateT:=StateT) participant handle).PreservesReachability config
      (fun _tr => True)
      (fun state tr => tr.at? handle = some (PersistentGlobalState.State.TracePart.Exec.mk ({ participant, state }: LocalState StateT)))
  := by
    unfold Traceful.PreservesReachability
    intro tr h_reach h_pre

    apply Traceful.PreservesReachabilityFrom.bind
    . apply PersistentGlobalState.getGlobalState.preservesReachability
    . assumption
    . assumption
    intro local_state tr_state h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom.bind
    . apply guard_preservesReachability
    . assumption
    . assumption
    intro _ tr h_post h_reach h_le

    apply Traceful.PreservesReachabilityFrom.pure
    . assumption
    . grind[LocalState]
    done

end Proof

end State

end DY.PersistentLocalState
