module

import Init.Control.Lawful.Basic
public import Lean
public import DY.Bytes.Basic
public import DY.Trace.Basic
import all DY.Trace.Basic
public import DY.Trace.Monad
import all DY.Trace.Monad
public import DY.Trace.Reachability
import all DY.Trace.Reachability
public import DY.Trace.Invariant
public import DY.Label

public import DY.Trace.Manipulation
import all DY.Trace.Manipulation

public import DY.Trace.Reachability


namespace DY

public
def getEntry?
  [ExecTrace.Def] {EntryT: Type} [ExecTrace.Has EntryT]
  (timestamp: Nat)
  : Traceful (Option EntryT)
:=
  Traceful.mk (fun tr =>
    let result : Option EntryT := tr.at? timestamp
    -- always outputs an Optional (Optional ...), i.e. does not fail
    (some result, ⟨ tr, by grind ⟩ )
  )

@[instance]
public
theorem getEntry?.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  {ExecEntryT ProofEntryT: Type}
  [ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT]
  [ProofTrace.Part ExecEntryT ProofEntryT]
  [Trace.Invariant.Part ProofEntryT]
  [ExecTrace.Has ExecEntryT]
  [ProofTrace.Has ProofEntryT]
  [Trace.Invariant.Has ProofEntryT]
  (timestamp: Nat)
  : HoareTriple
    (getEntry? timestamp: Traceful (Option ExecEntryT))
    (fun _ => True)
    (fun entry tr =>
      (entry.map
      ( fun x =>
        (∃ proofEntry: ProofEntryT,
        x = ProofTrace.Part.erase proofEntry ∧
        Trace.Invariant.Part.Invariant (tr.prefix timestamp) proofEntry ∧
        tr.at? timestamp = some proofEntry)
      )).getD True
    )
:= by
  apply HoareTriple.mk
  simp only [Triple, wp, getEntry?, Traceful.run_mk]
  intro trProof h_pre h_inv
  exists trProof
  simp only [h_inv, Trace.le_refl, and_true]
  cases h: (trProof.at? timestamp: Option ProofEntryT)
  · simp_all [Trace.at?_erase_eq_none]
  rename_i proofEntry
  simp
  have := Trace.at?_erase_eq_some trProof timestamp proofEntry h
  simp[this]
  rewrite [← Trace.Invariant.Has.invariant_commutes]
  grind [Trace.at?_eq_some_iff, Trace.invariant_at]








-- there is a getEntry.proof already, so we have to define a new getEntry function
public
def getEntryExtended
  [ExecTrace.Def] {EntryT: Type} [ExecTrace.Has EntryT]
  (timestamp: Nat)
  : Traceful EntryT
:=
  Traceful.mk (fun tr =>
    let result := tr.at? timestamp
    (result, ⟨ tr, by grind ⟩ )
  )

@[expose, grind, simp]
public def getEntryExtended.post
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  {ExecEntryT ProofEntryT: Type}
  [ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT]
  [ProofTrace.Part ExecEntryT ProofEntryT]
  [Trace.Invariant.Part ProofEntryT]
  [ExecTrace.Has ExecEntryT]
  [ProofTrace.Has ProofEntryT]
  (timestamp : Nat)
  (entry : ExecEntryT) (tr : ProofTrace) : Prop
:=
      ∃ proofEntry: ProofEntryT,
      entry = ProofTrace.Part.erase proofEntry ∧
      Trace.Invariant.Part.Invariant (tr.prefix timestamp) proofEntry ∧
      tr.at? timestamp = some proofEntry

public theorem getEntryExtended.post_le
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  {ExecEntryT : Type}
  [ExecEntryAssociatedWithProofEntry ExecEntryT ExecEntryT]
  [ProofTrace.Part ExecEntryT ExecEntryT]
  [ExecTrace.Has ExecEntryT]
  [ProofTrace.Has ExecEntryT]
  [Trace.Invariant.Part ExecEntryT]
  [Trace.Invariant.Has ExecEntryT]
  (tr1 tr2 : ProofTrace)
  (timestamp : Nat) (entry : ExecEntryT)
  : tr1 ≤ tr2
  → getEntryExtended.post timestamp entry tr1
  → getEntryExtended.post timestamp entry tr2
  := by
    grind

grind_pattern [grind_mono] getEntryExtended.post_le =>
tr1 ≤ tr2, getEntryExtended.post timestamp entry tr1

@[instance]
public
theorem getEntryExtended.proof
  [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]
  {ExecEntryT ProofEntryT: Type}
  [ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT]
  [ProofTrace.Part ExecEntryT ProofEntryT]
  [Trace.Invariant.Part ProofEntryT]
  [ExecTrace.Has ExecEntryT]
  [ProofTrace.Has ProofEntryT]
  [Trace.Invariant.Has ProofEntryT]
  (timestamp: Nat)
  : HoareTriple
    (getEntryExtended timestamp: Traceful ExecEntryT)
    (fun _ => True)
    (fun entry tr => getEntryExtended.post timestamp entry tr)
:= by
  apply HoareTriple.mk
  simp only [Triple, wp, getEntryExtended, Traceful.run_mk]
  intro trProof h_pre h_inv
  exists trProof
  split
  · grind
  simp only [h_inv, Trace.le_refl, and_true]
  rename_i trProof execEntry heq
  cases h: (tr_proof'.at? timestamp: Option ProofEntryT)
  · simp_all [Trace.at?_erase_eq_none]
  rename_i proofEntry
  exists proofEntry
  have := Trace.at?_erase_eq_some tr_proof' timestamp proofEntry h
  constructor
  · grind
  rewrite [← Trace.Invariant.Has.invariant_commutes]
  grind [Trace.at?_eq_some_iff, Trace.invariant_at]

public
theorem getEntryExtended.preservesReachability
  [ExecTrace.Def] {EntryT: Type} [ExecTrace.Has EntryT]
  (config : TransitionSystem)
  (handle : Nat)
  : (getEntryExtended handle).PreservesReachability config (fun _tr => True) (fun (entry:EntryT) tr => tr.at? handle = some entry) := by
    intro tr h_reach h_pre
    constructor
    . simp
      exact h_reach
    . grind[Trace.at?_append_length]
    done


end DY
