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


-- could probably be generalized
public
theorem Trace.at?_append_append_length
  {EntryT EntryT2 α: Type} [TraceEntryHas EntryT α] [TraceEntryHas EntryT2 α]
  (tr: Trace α) (entry: EntryT) (other_entry: EntryT2)
  : ((tr.append entry).append other_entry).at? tr.length = ((tr.append entry).at? tr.length : Option EntryT)
:= by
  grind [Trace.append, Trace.at?, Trace.at, Trace.length, TraceEntryHas.proj_eq_some_iff_eq_inj]


end DY
