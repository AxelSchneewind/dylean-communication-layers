module

meta import DY.Trace.Grind
public meta import DY.Meta.CombineMacro

public import DY.Trace.Basic
import all DY.Trace.Basic

namespace DY

-- Generic trace definition
public
theorem Trace.at?.mono'
  {EntryT α: Type} [TraceEntryHas EntryT α]
  (tr1 tr2: Trace α) (i: Nat)
  : tr1 ≤ tr2 →
    i < tr1.length →
    match (tr2.at? i: Option EntryT) with
    | some res => tr1.at? i = some res
    | none => True
:= by
  simp only [Trace.at?]
  grind

grind_pattern Trace.at?.mono' => tr1 ≤ tr2, tr1.at? (EntryT := EntryT) i
grind_pattern [grind_mono] Trace.at?.mono' => tr1 ≤ tr2, i < tr1.length, tr2.at? (EntryT := EntryT) i

end DY
