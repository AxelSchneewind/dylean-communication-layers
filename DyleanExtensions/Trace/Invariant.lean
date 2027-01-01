module

public import DY.Trace.Basic
import all DY.Trace.Basic
public meta import DY.Trace.Grind
public meta import DY.Meta.CombineMacro

public import DY.Trace.Invariant
import all DY.Trace.Invariant

namespace DY

public
theorem Trace.invariant_prefix
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  (tr: ProofTrace)
  (i: Nat)
  (h_i: i < tr.length)
  : tr.Invariant →
    (tr.prefix i).Invariant
:= by
  cases tr
  dsimp only [Trace.Invariant]
  grind


public
theorem Trace.invariant_at?_helper
  {ExecT : outParam Type}
  {ProofT: Type}
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [ExecTrace.Has ExecT]
  [ProofTrace.Part ExecT ProofT]
  [ProofTrace.Has ProofT]
  [Trace.Invariant.Part ProofT]
  [Trace.Invariant.Has ProofT]
  (tr: ProofTrace)
  [Trace.Invariant.Part ProofTrace.Entry]
  (i: Nat)
  (h: i < tr.length)
  (isSome: ((tr.at? i) : Option ProofT).isSome)
  (inv :  ProofTrace.Entry.Invariant (tr.prefix i) ((tr.at i) h))
  : Trace.Invariant.Part.Invariant (tr.prefix i) (((tr.at? i) : Option ProofT).get isSome)
:= by
  let opt_entry : Option ProofT := (tr.at? i : Option ProofT)
  let entry : ProofT := opt_entry.get (by grind)
  let pentry : ProofTrace.Entry := tr.at i h

  have eq: (tr.at? i) = some entry := by grind
  have eq2: (tr.at i h) = TraceEntryHas.inj entry := by grind[Trace.at?_eq_some_iff]

  simp[eq]
  rw[eq2] at inv
  have comm := Trace.Invariant.Has.invariant_commutes (tr.prefix i) (entry)
  rw[comm] at inv
  assumption



public
theorem Trace.invariant_at?
  {ExecT : outParam Type}
  {ProofT: Type}
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  [ExecTrace.Has ExecT]
  [ProofTrace.Part ExecT ProofT]
  [ProofTrace.Has ProofT]
  [Trace.Invariant.Part ProofT]
  [Trace.Invariant.Has ProofT]
  (tr: ProofTrace)
  (i: Nat)
  (h_inv: tr.Invariant)
  (some: ((tr.at? i) : Option ProofT).isSome)
  : Trace.Invariant.Part.Invariant (tr.prefix i) (((tr.at? i) : Option ProofT).get (by grind))
:= by
  have := Trace.invariant_at tr i (by grind) h_inv
  apply Trace.invariant_at?_helper
  assumption

end DY
