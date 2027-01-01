module

meta import DY.Trace.Grind
public meta import DY.Meta.CombineMacro

public import DY.Trace.Basic
import all DY.Trace.Basic

namespace DY

-- could probably be generalized
public
theorem Trace.at?_append_append_length
  {EntryT EntryT2 α: Type} [TraceEntryHas EntryT α] [TraceEntryHas EntryT2 α]
  (tr: Trace α) (entry: EntryT) (other_entry: EntryT2)
  : ((tr.append entry).append other_entry).at? tr.length = ((tr.append entry).at? tr.length : Option EntryT)
:= by
  grind [Trace.append, Trace.at?, Trace.at, Trace.length, TraceEntryHas.proj_eq_some_iff_eq_inj]


end DY
