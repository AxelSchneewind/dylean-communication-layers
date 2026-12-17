module

public import DY.Trace.Basic
import all DY.Trace.Basic
public meta import DY.Trace.Grind
public meta import DY.Meta.CombineMacro

public import DY.Trace.Invariant
import all DY.Trace.Invariant

namespace DY

public
theorem Trace.invariant_at?
  {EntryT:Type}
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  [ExecTraceTypes.Has EntryT]
  [ErasableProofEntry EntryT EntryT]
  [SubTraceInvariant EntryT]
  [ProofTraceTypes.Has EntryT]
  (tr: ProofTrace)
  (i: Nat)
  (entry: EntryT)
  (h_i: tr.at? i = some entry)
  : tr.Invariant →
    SubTraceInvariant.invariant (tr.prefix i) entry
:= by
  cases tr
  dsimp only [Trace.append, Trace.Invariant]
  sorry

end DY
