import M0.Runtime.Kspace.Cache.Restore.Proof

/-! Use the five original allocator spills at the page-table call
site. The abstract epilogue accepts every saved register file. -/
namespace M0.Runtime.Kspace.Cache.Restore
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def caller (r : RegMap) := (r.set 1 Next.allocReturn).set 2 Next.tableSP

theorem initial {r : RegMap} {m : Memory}
    (saved : ∀ x ∈ Next.spills r, Word m (physical x.1) 8 x.2) :
    Saved (caller r) Next.allocSP m := by
  have layout : ∀ i ∈ Next.allocSave, i.1 ≠ 2 ∧
      legal (Next.allocSP + i.2.signExtend 64) 8 imageBank = true := by decide +kernel
  intro i hi
  have slot := saved _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun c : BitVec 5 × BitVec 12 =>
    ((((r.set 1 Next.allocReturn).set 2 Next.allocSP).get 2 + c.2.signExtend 64),
      ((r.set 1 Next.allocReturn).set 2 Next.allocSP).get c.1)) hi))
  have eq : (caller r).get i.1 = ((r.set 1 Next.allocReturn).set 2 Next.allocSP).get i.1 := by
    simp only [caller,RegMap.get,RegMap.set,ite_eq_right (layout i hi).1]
  rw [eq]
  exact ⟨(layout i hi).2,slot⟩

theorem target (r : RegMap) : exitPC (caller r) = Next.allocReturn := by
  change jumpPc Next.allocReturn = _
  kernel_rfl

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {r : RegMap}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready r s) :
    (contract cpu r s).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Kspace.Cache.Restore
