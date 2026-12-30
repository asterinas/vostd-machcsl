import M0.Runtime.Kspace.Table.DirectMap.Choose.Link
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Spec

/-! Specialize the arbitrary-address iterator to the first call.
The direct-map base is aligned at all four levels. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {s : State} {d : Nat} {limit : PAddr}

theorem initialPage (range : Cursor.Range limit) :
    largest 0 (direct 0) limit = .large (first limit) := by
  have upper : (Page.large .fourth).Fits 0 (direct 0) limit ↔ 2^39 ≤ limit.toNat := by
    rw [Page.fits_iff]
    exact ⟨fun h => h.1,fun h => ⟨h,by decide +kernel,by decide +kernel⟩⟩
  have lower : (Page.large .third).Fits 0 (direct 0) limit :=
    Page.fits_iff.mpr ⟨range.low,by decide +kernel,by decide +kernel⟩
  simp only [largest,upper,ite_eq_left lower,first,Cursor.wide,decide_eq_true_eq]
  split <;> rfl

theorem initialFits (range : Cursor.Range limit) : Page.base.Fits 0 (direct 0) limit := by
  have bound := range.low
  exact Page.fits_iff.mpr ⟨by change 4096 ≤ limit.toNat; omega,by decide +kernel,by decide +kernel⟩

theorem firstFits (range : Cursor.Range limit) : limit.ult (first limit).word = false := by
  have fit := largest_fits (initialFits range)
  rw [initialPage range] at fit
  exact fit.1

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem select (h : Begin s d limit) (room : Cursor.Room d) (range : Cursor.Range limit) :
    ∃ t, Binary.path phys K cpu cfg choosePC (s.own cpu) selectRows
      advancePC (t.own cpu) ∧ Invoke.Ready t d limit (first limit) ∧
      t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 ∧ savedBounds t = savedBounds s := by
  have start : Choose.Ready s d 0 (direct 0) limit :=
    ⟨room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩
  obtain ⟨t,path,out,eq⟩ := Choose.run cpu hc image access start (by decide +kernel)
    (initialFits range)
  rw [initialPage range] at out
  exact ⟨t,path,⟨rfl,room,range,out.space,out.stack,out.address,out.level,out.width,
    out.size,out.target,out.flags,out.kind,out.present,out.stride⟩,eq⟩

end M0.Runtime.Kspace.Table.DirectMap
