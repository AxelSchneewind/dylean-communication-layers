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
  [ExecTraceTypes] {EntryT: Type} [ExecTraceTypes.Has EntryT]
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
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  {ExecEntryT ProofEntryT: Type}
  [ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT]
  [ErasableProofEntry ExecEntryT ProofEntryT]
  [SubTraceInvariant ProofEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  (timestamp: Nat)
  : HoareTriple
    (getEntry? timestamp: Traceful (Option ExecEntryT))
    (fun _ => True)
    (fun entry tr =>
      (entry.map
      ( fun x =>
        (∃ proofEntry: ProofEntryT,
        x = ErasableProofEntry.erase proofEntry ∧
        SubTraceInvariant.invariant (tr.prefix timestamp) proofEntry ∧
        tr.at? timestamp = some proofEntry)
      )).getD True
    )
:= by
  apply HoareTriple.mk
  simp only [hoareTriple, wp, getEntry?, Traceful.run_mk]
  intro trProof h_pre h_inv
  exists trProof
  simp only [h_inv, Trace.le_refl, and_true]
  cases h: (trProof.at? timestamp: Option ProofEntryT)
  · simp_all [ProofTrace.Entry.at?_eq_none_erase]
  rename_i proofEntry
  simp
  have := ProofTrace.Entry.at?_eq_some_erase trProof timestamp proofEntry h
  simp[this]
  rewrite [← TraceInvariant.Has.inv_commutes]
  grind [Trace.at?_eq_some, Trace.invariant_at]








-- there is a getEntry.proof already, so we have to define a new getEntry function
public
def getEntryExtended
  [ExecTraceTypes] {EntryT: Type} [ExecTraceTypes.Has EntryT]
  (timestamp: Nat)
  : Traceful EntryT
:=
  Traceful.mk (fun tr =>
    let result := tr.at? timestamp
    (result, ⟨ tr, by grind ⟩ )
  )

@[expose, grind, simp]
public def getEntryExtended.post
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  {ExecEntryT ProofEntryT: Type}
  [ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT]
  [ErasableProofEntry ExecEntryT ProofEntryT]
  [SubTraceInvariant ProofEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  (timestamp : Nat)
  (entry : ExecEntryT) (tr : ProofTrace) : Prop
:=
      ∃ proofEntry: ProofEntryT,
      entry = ErasableProofEntry.erase proofEntry ∧
      SubTraceInvariant.invariant (tr.prefix timestamp) proofEntry ∧
      tr.at? timestamp = some proofEntry

public theorem getEntryExtended.post_le
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  {ExecEntryT : Type}
  [ExecEntryAssociatedWithProofEntry ExecEntryT ExecEntryT]
  [ErasableProofEntry ExecEntryT ExecEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes.Has ExecEntryT]
  [SubTraceInvariant ExecEntryT]
  [TraceInvariant.Has ExecEntryT]
  (tr1 tr2 : ProofTrace)
  (timestamp : Nat) (entry : ExecEntryT)
  : tr1 ≤ tr2
  → getEntryExtended.post timestamp entry tr1
  → getEntryExtended.post timestamp entry tr2
  := by
    grind

grind_pattern [grind_later] getEntryExtended.post_le =>
tr1 ≤ tr2, getEntryExtended.post timestamp entry tr1

@[instance]
public
theorem getEntryExtended.proof
  [ExecTraceTypes] [ProofTraceTypes] [TraceInvariant]
  {ExecEntryT ProofEntryT: Type}
  [ExecEntryAssociatedWithProofEntry ExecEntryT ProofEntryT]
  [ErasableProofEntry ExecEntryT ProofEntryT]
  [SubTraceInvariant ProofEntryT]
  [ExecTraceTypes.Has ExecEntryT]
  [ProofTraceTypes.Has ProofEntryT]
  [TraceInvariant.Has ProofEntryT]
  (timestamp: Nat)
  : HoareTriple
    (getEntryExtended timestamp: Traceful ExecEntryT)
    (fun _ => True)
    (fun entry tr => getEntryExtended.post timestamp entry tr)
:= by
  apply HoareTriple.mk
  simp only [hoareTriple, wp, getEntryExtended, Traceful.run_mk]
  intro trProof h_pre h_inv
  exists trProof
  split
  · grind
  simp only [h_inv, Trace.le_refl, and_true]
  rename_i trProof execEntry heq
  cases h: (tr_proof'.at? timestamp: Option ProofEntryT)
  · simp_all [ProofTrace.Entry.at?_eq_none_erase]
  rename_i proofEntry
  exists proofEntry
  have := ProofTrace.Entry.at?_eq_some_erase tr_proof' timestamp proofEntry h
  constructor
  · grind
  rewrite [← TraceInvariant.Has.inv_commutes]
  grind [Trace.at?_eq_some, Trace.invariant_at]

public
theorem getEntryExtended.preservesReachability
  [ExecTraceTypes] {EntryT: Type} [ExecTraceTypes.Has EntryT]
  (config : ReachabilityConfig)
  (handle : Nat)
  : (getEntryExtended handle).PreservesReachability config (fun _tr => True) (fun (entry:EntryT) tr => tr.at? handle = some entry) := by
    intro tr h_reach h_pre
    constructor
    . simp
      exact h_reach
    . grind[Trace.at?_append]
    done


end DY
