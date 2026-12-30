import M0.Runtime.Kspace.Table.Boot.FirstMapping
import M0.Runtime.Kspace.Table.DirectMap.Loop.Link

/-! Recover the live iterator from the first successful call. Its
stride and remaining size come from the callee-save slots. The linked
image already lies above 2 GiB, so a second 1 GiB request fits. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32} {real : BootImage}

def secondPA : PAddr := 2^30
def suffixBytes (b : BootConfig) := b.limit - secondPA

theorem suffixLength (p : Plan b) :
    2^30 ≤ (suffixBytes b).toNat ∧ secondPA.toNat + (suffixBytes b).toNat = b.limit.toNat := by
  have bottom : 2^31 ≤ (M0.Regions.Normalize.layoutFor b).kernelEnd := by
    rw [←p.base,p.table_eq]
    decide +kernel
  have top := p.top.1
  have addr := p.end_le
  have exactAddr : b.limit.toNat = b.ram.limit := Nat.mod_eq_of_lt p.top.2
  unfold metaStart copyStart copiesStart at addr
  have offset : secondPA.toNat = 2^30 := by decide +kernel
  have le : secondPA ≤ b.limit := BitVec.le_def.mpr (by omega)
  rw [suffixBytes,BitVec.toNat_sub_of_le le]
  omega

theorem suffixNonempty (p : Plan b) : suffixBytes b ≠ 0 := by
  intro empty
  have h := (suffixLength p).1
  rw [empty] at h
  revert h
  decide +kernel

theorem suffixRange (p : Plan b) (cov : Descriptor.covered b) :
    Loop.Range b.limit secondPA (suffixBytes b) :=
  ⟨Cursor.Range.ofPlan p cov,(suffixLength p).2,by decide +kernel⟩

theorem secondPage (p : Plan b) :
    Loop.selected secondPA (suffixBytes b) = .large .third := by
  have unaligned : ¬(Page.large .fourth).Fits secondPA (direct secondPA) (suffixBytes b) :=
    fun h => (by decide +kernel : secondPA.toNat % (Page.large .fourth).width ≠ 0)
      (Page.fits_iff.mp h).2.1
  have fits : (Page.large .third).Fits secondPA (direct secondPA) (suffixBytes b) :=
    Page.fits_iff.mpr ⟨(suffixLength p).1,by decide +kernel,by decide +kernel⟩
  rw [Loop.selected,largest,ite_eq_right unaligned,ite_eq_left fits]

theorem FirstMapping.loopReady (h : FirstMapping img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Loop.Ready t cursorDepth secondPA (suffixBytes b) := by
  obtain ⟨_,prior,moved⟩ := h
  obtain ⟨_,_,_,_,space,_,_,_⟩ := prior.fields p cov small
  obtain ⟨_,one,two⟩ := moved.edits
  obtain ⟨_,z,_,⟨_,_,mapped⟩,tail⟩ := prior
  obtain ⟨_,ready,out⟩ := mapped.trace
  have kept (k : BitVec 5) (mem : k ∈ DirectMap.Enter.slots.map Prod.fst)
      (ok : k ∉ [1,2,11,12,13,14,15,16]) : t.regs.get k = z.regs.get k :=
    (moved.keeps k ok).trans (tail.restored k mem)
  have width : (Page.large (DirectMap.first b.limit)).word = secondPA := by
    rw [DirectMap.first,small]; rfl
  refine ⟨cursorRoom,fun ok => two.has (one.has (space ok)),moved.stack,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [kept 25 (by decide +kernel) (by decide),out.following,width]; rfl
  · rw [kept 19 (by decide +kernel) (by decide),out.size,width]; rfl
  · rw [kept 20 (by decide +kernel) (by decide),out.target,width,←direct_add]; rfl
  · exact (kept 21 (by decide +kernel) (by decide)).trans ((out.keeps 21 (by decide)).trans ready.stride)
  · exact (kept 22 (by decide +kernel) (by decide)).trans ((out.keeps 22 (by decide)).trans ready.flags)
  · exact (kept 23 (by decide +kernel) (by decide)).trans ((out.keeps 23 (by decide)).trans ready.kind)
  exact (kept 24 (by decide +kernel) (by decide)).trans ((out.keeps 24 (by decide)).trans ready.present)

end M0.Runtime.Kspace.Table.Boot
