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
abbrev appendEntry.reachability
  [ExecTraceTypes]
  {ExecEntryT : Type}
  [ExecTraceTypes.Has ExecEntryT]
  : ReachabilityConfig := ReachabilityConfig.make (fun (x:ExecEntryT) => appendEntry x)

public
theorem appendEntry.preservesReachability
  {ExecEntryT : Type}
  [ExecTraceTypes]
  [ExecTraceTypes.Has ExecEntryT]
  (config : ReachabilityConfig)
  (entry : ExecEntryT)
  : (appendEntry entry).PreservesReachability config (fun _x => True) (fun out tr => tr.at? out = some entry) := by
    simp only [appendEntry, Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom, Traceful.run_mk]
    intro tr h_reach _
    constructor
    . -- QUESTION: how to prove that? See Reachable definition
      sorry
    . grind[Trace.at?_append]


-- public
-- theorem appendEntry.preservesReachability
--   {ExecEntryT : Type}
--   [ExecTraceTypes]
--   [ExecTraceTypes.Has ExecEntryT]
--   [TraceEntryHas ExecEntryT ExecTrace.Entry]
--   (config : ReachabilityConfig)
--   [ReachabilityConfig.Has (appendEntry.reachability (ExecEntryT:=ExecEntryT)) config ]
--   (input : (appendEntry.reachability (ExecEntryT:=ExecEntryT)).Input)
--   : (((appendEntry.reachability (ExecEntryT:=ExecEntryT))).step input).snd.PreservesReachability config (fun _x => True) (fun out tr => (tr.at? out).isEqSome entry)
--   := by
--     let appendEntry.reachability := (appendEntry.reachability (ExecEntryT:=ExecEntryT))
--     dsimp only [Traceful.PreservesReachability, Traceful.PreservesReachabilityFrom]
--     intro tr h_reach h_pre
--     apply And.intro
--     · unfold appendEntry
--       simp[Traceful.run_mk]
--       -- rewrite [ReachabilityConfig.Has.pf_step appendEntry.reachability config]
--       -- apply Trace.Reachable.Step (ReachabilityConfig.Has.inj input) <;>
--       -- grind [ReachabilityConfig.Has.pf_pre]
--       sorry
--     · unfold appendEntry
--       simp[Traceful.run_mk]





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
    (fun entry tr =>
      ∃ proofEntry: ProofEntryT,
      entry = ErasableProofEntry.erase proofEntry ∧
      SubTraceInvariant.invariant (tr.prefix timestamp) proofEntry ∧
      tr.at? timestamp = some proofEntry
    )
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
  [ExecTraceTypes.Has EntryT]
  (config : ReachabilityConfig)
  (handle : Nat)
  : (getEntryExtended handle).PreservesReachability config (fun _x => True) (fun (entry:EntryT) tr => tr.at? handle = some entry) := by
  dsimp only [getEntryExtended, Traceful.PreservesReachability]
  intro tr h_reach h_pre
  -- apply Traceful.run_mk
  sorry

end DY
