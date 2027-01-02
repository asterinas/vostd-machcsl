import M0.Runtime.Kspace.Table.Boot.KernelMap.Install.Enter
import M0.Runtime.Kspace.Table.Boot.Install.Series.Spec

/-! The linked image fits in the newly locked table. Its first checked slot
is the start of the executable series, even if the free pool has since run out. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)
open DirectMap
open Linear Linear.Fill

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u : State} {a word : PAddr} {img : Image} {inv : Cached.Inventory}

def batch (inv : Cached.Inventory) (word : PAddr) : Install.Series.Request :=
  ⟨KA.linked.physBase,KA.kernelBase,kernelLength,.base,.base,leaf inv,word,true⟩

theorem batchValid (inv : Cached.Inventory) (word : PAddr) :
    Install.Series.Valid (batch inv word) := by
  refine ⟨span,?_,Nat.le_refl _,fun _ _ cross => (cross.1 rfl).elim⟩
  change KA.linked.physBase.toNat + kernelLength.toNat ≤ 2^54
  decide +kernel

theorem batchSize (inv : Cached.Inventory) (word : PAddr) :
    let q := batch inv word
    q.first = 0 ∧ q.steps = 144 ∧ q.bytes q.steps = 0 ∧
      q.address q.steps = stop ∧ q.pc q.steps = Loop.finishedPCAt .kernel := by
  simp only [batch,Install.Series.Request.pc,Install.Series.Request.steps,
    Install.Series.Request.mapper,Install.Series.Request.first,Install.Series.Request.bytes,
    Install.Series.Request.address]
  decide +kernel

theorem Mapping.prepared (h : Mapping img b s a word inv) (out : Entered s t)
    (live : Live img b t.mem a word inv) :
    Install.Series.Prepared b (batch inv word) t 0 := by
  obtain ⟨v,call⟩ := h.call
  refine ⟨⟨⟨out.cursor,out.tag,out.factor,out.bias⟩,out.stack,out.arg,live.guardAt,
    out.fields.level,live.held.frame,live.mapped,?_,?_,out.space,out.request,live.held.level,
    live.count,live.stock.isa,?_⟩,⟨s,v,?_,out.saved⟩,out.fields.stop,out.fields.current,
    (out.keeps 3 (by decide)).trans h.gp⟩
  · rw [Install.Series.Request.index,(batchSize inv word).1]
    change Check.shiftedLevel .base KA.kernelBase &&& 511 = Table.Enter.ord 0
    decide +kernel
  · rw [Install.Series.Request.index,(batchSize inv word).1]
    decide
  · change Borrow.Encode.guardMask &&& KA.linked.physBase = 0
    decide +kernel
  let q := batch inv word
  rw [Install.Series.Request.bytes,Install.Series.Request.target,Install.Series.Request.address,
    (Install.Series.zero q.page q.pa).1,(Install.Series.zero q.page q.va).1,
    (Install.Series.zero q.page q.amount).2]
  exact call

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
include hc image p

theorem enterBatch (h : Mapping img b s a word inv) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      (s.own cpu) DirectMap.Enter.rows Check.entry (t.own cpu) ∧
      Install.Series.Prepared b (batch inv word) t 0 ∧ Live img b t.mem a word inv ∧
      DirectMap.Enter.Saved cursorDepth s.regs t.mem := by
  obtain ⟨t,path,out⟩ := enterLeaf (rsw := rsw) cpu hc image h
  have live := h.retain p out
  exact ⟨t,path,h.prepared out live,live,out.saved⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap
