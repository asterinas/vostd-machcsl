import M0.Runtime.Geometry.Pipeline.Boot

/-! The continuous contract is `Input.fullValid`, with memory and
request guarantees in `FullTrace.requests` and `Boot.fields`. The
independent ABI lemmas below also support callers that have not yet
provided a CPU extension certificate. They share the published bytes
and do not assert execution of any instructions between functions. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

open Iris M0.Runtime.Allocation M0.Runtime.Geometry.Selection

variable {rs : List Region} {top : Nat} {b : BootConfig} {s : State}

theorem allCodeOK (img : Image) (base : Mapped.codeOK img program.rows = true)
    (normalizer : Mapped.codeOK img (Early.code Search.allSites) = true)
    (allocator : Mapped.codeOK img (Early.code Selection.tableSites) = true) :
    Mapped.codeOK img allCode = true := by
  rw [allCode,code,Mapped.codeOK_append,Mapped.codeOK_append,base,normalizer,allocator]
  rfl

structure Calls (h : Input rs top) (mem : Backing rs top b.ram) (vs : Bytes)
    (r : RegMap) (xs d : Bytes) (ra : PAddr) (ns : List Nat) : Prop where
  run : let output := Search.result rs top
    let pools := vacant.select output
    ∃ t, Early.run Allocator.checkPC (entryState r xs d vs)
      ((pre ++ trace vacant output) ++ (finish pools.hasHigh).flatten) b.ram = some (Allocator.retPC,t) ∧
      inspectFor pools t = some (Allocator.tableMem vs) ∧
      Batch.Result (h.backed mem).arena (caller t ra) pools.cursors ns (freeRows output) b.ram
  disjoint : (events rs top ns).Pairwise (fun a c => ∀ x, a.covers x → ¬ c.covers x)
  available : ∀ a ∈ events rs top ns, ∀ x, a.covers x → x < top ∧ Available rs x

theorem Input.link (h : Input rs top) (p : Plan b allowHigh)
    (a : Aligned rs top s) (saved : Bridge.Saved s.mem) :
    ∃ t vs, Trace b rs top s t ∧ Output rs top s.mem t vs ∧
      ∀ (mem : Backing rs top b.ram), 4096 ≤ b.ram.base →
      ∀ (r : RegMap) (xs d : Bytes) (ra : PAddr) (ns : List Nat),
        (∀ n ∈ ns, Batch.Bounded n) → Calls (b := b) h mem vs r xs d ra ns := by
  obtain ⟨t,vs,tr,out⟩ := h.produce p a saved
  refine ⟨t,vs,tr,out,?_⟩
  intro mem lo r xs d ra ns bounded
  obtain ⟨_,disjoint,avail⟩ := h.requests mem ns fun n m => (bounded n m).1
  exact ⟨h.initialize out.pub mem p.image lo r xs d ra ns bounded,disjoint,avail⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Input.linkValid (h : Input rs top) (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (within : b.ram.Within machine.ram) (p : Plan b allowHigh)
    (a : Aligned rs top s) (saved : Bridge.Saved s.mem) :
    ∃ t vs, Mapped.path (GF := GF) cpu cfg start (s.own cpu) code KA.extensionInit (t.own cpu) ∧
      Output rs top s.mem t vs ∧ ∀ (r : RegMap) (xs d : Bytes),
      (tableContract (GF := GF) cpu (Search.result rs top) r xs d vs).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,vs,tr,out⟩ := h.produce p a saved
  have image : imageBank.Within machine.ram :=
    ⟨Nat.le_trans within.1 p.image.1,Nat.le_trans p.image.2 within.2⟩
  exact ⟨t,vs,tr.path cpu hc within,out,h.tableValid out.pub cpu hc image⟩

end M0.Runtime.Geometry.Pipeline
