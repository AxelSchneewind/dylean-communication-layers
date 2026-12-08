module

public import DY.Trace
public import DY.Bytes
public import DY.Actions.PersistentGlobalState
import all DY.Actions.PersistentGlobalState
import DY.Meta.Step

public import DY.Actions.PersistentLocalState
import all DY.Actions.PersistentLocalState

import all DyleanExtensions.Manipulation

namespace DY.PersistentLocalState

section State

section Proof

public
theorem storeLocalState.preservesReachability
  {StateT: Type}
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [ExecTraceTypes] [ExecTraceTypes.Has (State.ExecEntryT StateT)]
                   [ExecTraceTypes.Has (PersistentGlobalState.State.ExecEntryT (LocalState StateT))]
  (participant: Participant) (state: StateT)
  (config : ReachabilityConfig)
  : (storeLocalState participant state).PreservesReachability config (fun tr => True) (fun index tr => tr.at? index = some (PersistentGlobalState.State.ExecEntryT.mk ({ participant, state }: LocalState StateT))) := by
  unfold storeLocalState PersistentGlobalState.storeGlobalState
  simp[Traceful.PreservesReachability]
  intro tr h_reach

  -- apply appendEntry.preservesReachability
  -- apply Traceful.PreservesReachability_base config _ _
  -- . sorry
  -- . sorry
  -- . sorry

  sorry

public
theorem getLocalState.preservesReachability
  {StateT: Type}
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [ExecTraceTypes] [ExecTraceTypes.Has (State.ExecEntryT StateT)]
                   [ExecTraceTypes.Has (PersistentGlobalState.State.ExecEntryT (LocalState StateT))]
  (participant: Participant) (handle: Nat)
  (config : ReachabilityConfig)
  : (getLocalState (StateT:=StateT) participant handle).PreservesReachability config
      (fun tr => ∃ state, tr.at? handle = some (PersistentGlobalState.State.ExecEntryT.mk ({ participant, state }: LocalState StateT)))
      (fun state tr => tr.at? handle = some (PersistentGlobalState.State.ExecEntryT.mk ({ participant, state }: LocalState StateT))) := by
  unfold getLocalState PersistentGlobalState.getGlobalState
  simp[Traceful.PreservesReachability]
  intro tr h_reach state h_pre
  apply Traceful.PreservesReachabilityFrom_bind
  . sorry -- apply getEntry.preservesReachability
  . assumption
  . sorry -- grind
  intro state tr h_post h_reach h_le
  -- apply Traceful.PreservesReachability_base config _ _
  -- . sorry
  -- . sorry
  -- . sorry
  repeat sorry

end Proof

end State

end DY.PersistentLocalState
