import M0.Runtime.Geometry.Pipeline.Call

/-! Continuous execution from aligned records through allocator return.
All four phases run on the very same memory. The fixed code window
covers all choices of tags, endpoints and allocator branches. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

open Iris Iris.BI Iris.ProofMode M0.Runtime.Allocation M0.Runtime.Reloc
open private M0.Runtime.Geometry.Selection.included from M0.Runtime.Geometry.Selection.Published

variable {rs : List Region} {top : Nat} {b : BootConfig} {s t : State}
  {n : Nat} {m : Memory}

/-- The middle call consumes the same publication that left the
normalizer. The final trace starts before lock acquisition. -/
structure FullTrace (b : BootConfig) (rs : List Region) (top n : Nat) (s t : State) : Prop where
  stages : ∃ u v vs, Trace b rs top s u ∧ Output rs top s.mem u vs ∧
    program.run b.ram KA.extensionInit u (2+n+9) = some (Allocator.callPC,v) ∧
    AtCall b rs top v vs ∧ CallTrace b (Search.result rs top) v t ∧
    Selected (Search.result rs top) v.mem t

/-- Allocation invocations share the live memory at the function
return. The caller supplies the AP frame and return address. -/
structure Requests (h : Input rs top) (mem : Backing rs top b.ram)
    (t : State) (ra : PAddr) (ns : List Nat) : Prop where
  calls : Batch.Result (h.backed mem).arena (Selection.caller t ra)
    (Selection.vacant.select (Search.result rs top)).cursors ns
    (Selection.freeRows (Search.result rs top)) b.ram
  disjoint : (events rs top ns).Pairwise (fun a c => ∀ x, a.covers x → ¬ c.covers x)
  available : ∀ a ∈ events rs top ns, ∀ x, a.covers x → x < top ∧ Available rs x

theorem FullTrace.requests (tr : FullTrace b rs top n s t) (h : Input rs top)
    (mem : Backing rs top b.ram) (image : imageBank.Within b.ram)
    (lo : 4096 ≤ b.ram.base) (ra : PAddr) (ns : List Nat)
    (bounded : ∀ n ∈ ns, Batch.Bounded n) : Requests (b := b) h mem t ra ns := by
  obtain ⟨_,_,_,_,_,_,_,_,out⟩ := tr.stages
  have backed := h.backed mem
  have calls := backed.calls (pre := Selection.caller t ra) image
    (Nat.le_trans lo backed.valid.low.lower) (out.fields backed) rfl ns bounded
  obtain ⟨_,disjoint,avail⟩ := h.requests mem ns fun n m => (bounded n m).1
  exact ⟨calls,disjoint,avail⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
  {i : M0.Runtime.Input machine dt pa fw}

theorem Input.full (h : Input rs top) (suitable : Geometry.Suitable i.config allowHigh)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (hn : Node.NoLeadingNop dt) (probe : Feature.Verified img dt n)
    (env : Boot i img s.mem) (a : Aligned rs top s) (saved : Bridge.Saved s.mem) :
    ∃ t, FullTrace i.config rs top n s t := by
  have p := i.plan suitable
  obtain ⟨u,vs,tr,out⟩ := h.produce p a saved
  obtain ⟨v,run,atCall⟩ := h.features suitable ok mapped hn probe env saved.hi out
  obtain ⟨t,call,result⟩ := h.call p.image atCall
  exact ⟨t,⟨u,v,vs,tr,out,run,atCall,call,result⟩⟩

def allCode := code ++ Early.code Selection.tableSites

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def fullContract (cpu : CPU) (b : BootConfig) (rs : List Region) (top n : Nat) (s : State) :
    Binary.Contract GF where
  entry := start
  exitPC := Allocator.retPC
  code := allCode
  pre := s.own cpu
  post := iprop% ∃ (t : State), ⌜FullTrace b rs top n s t⌝ ∗ t.own cpu

theorem FullTrace.path [BootWindow] (tr : FullTrace b rs top n s t)
    (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg) (within : b.ram.Within machine.ram) :
    Mapped.path (GF := GF) cpu cfg start (s.own cpu) allCode Allocator.retPC (t.own cpu) := by
  obtain ⟨u,v,_,head,_,probe,_,call,_⟩ := tr.stages
  obtain ⟨q,first,rest⟩ := call.steps
  have x := head.path cpu hc within
  have y := program.sound cpu hc within (transfer probe first)
  have z := Early.run_pathIn within cpu cfg hc _ _ _ _ _ rest
  have sub := M0.Runtime.Geometry.Selection.included (Search.result rs top)
    (Selection.vacant.select (Search.result rs top)).hasHigh
  refine Replay.Program.embed ((x.append y).append z) ?_
  intro row h
  rcases List.mem_append.mp h with left|right
  · rcases List.mem_append.mp left with m|m
    · exact List.mem_append.mpr (Or.inl m)
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl m)))
  exact List.mem_append.mpr (Or.inr (List.map_subset (fun i : Site => (i.pc,i.row)) sub right))

theorem Input.fullValid [BootWindow] (h : Input rs top) (cpu : CPU)
    {cfg : MConf} (hc : Config (GF := GF) cfg)
    (suitable : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (probe : Feature.Verified img dt n)
    (env : Boot i img s.mem) (a : Aligned rs top s) (saved : Bridge.Saved s.mem) :
    (fullContract (GF := GF) cpu i.config rs top n s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,tr⟩ := h.full suitable ok mapped hn probe env a saved
  unfold Binary.Contract.Valid
  dsimp only [fullContract]
  apply Binary.path.consequence (tr.path cpu hc i.supported.bank)
  · iintro H; iexact H
  iintro H
  iexists t
  iframe H
  ipureintro
  exact tr

end M0.Runtime.Geometry.Pipeline
