import M0.Runtime.Kspace.Table.Clear.Link
import M0.Runtime.Kspace.Pool.Transfer.Global.Model
import M0.Runtime.FrameAllocator.Drain.Result

/-! Relate the buddy allocator's logical free lists to physical RAM
ownership. The initial free list can contain pages below the loaded
kernel. The firmware handoff did not grant those pages to the kernel,
so they are identified separately from writable pages. -/
namespace M0.Runtime.Kspace.Table.Clear
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open M0.Regions.Normalize Pools Pool
open Drain (finalModel)
open Serve (block granted)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {a : PAddr} {k : Nat}

structure Candidate (b : BootConfig) (c : Cursors) (a : PAddr) : Prop where
  frame : Slot.Frame b a
  unclaimed : Mark.Unclaimed b c a

theorem ofCoverage (p : Plan b) (supply : Captured.Supply b c r)
    (cov : Descriptor.covered b) (frame : Slot.Frame b a)
    (inside : Success.Covered (finalModel b c) a.toNat) :
    Candidate b c a :=
  ⟨frame,(Drain.allocated p supply cov frame).mpr inside⟩

theorem selected (p : Plan b) (supply : Captured.Supply b c r)
    (cov : Descriptor.covered b) (small : k < 32) (hit : granted (finalModel b c) k) :
    Candidate b c (block (finalModel b c) k) := by
  have mem := Transfer.Global.member small hit
  obtain ⟨j,present,part⟩ := List.mem_flatMap.mp (Drain.member.mp mem)
  obtain ⟨lo,hi,_,aligned⟩ := (Drain.partition p supply cov present).member part
  let a := block (finalModel b c) k
  have valid : (Advance.value b c j).contains a :=
    ⟨lo,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Split.pos _)) hi⟩
  have align : a.toNat % 4096 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero aligned))
  have frame := (Advance.bounded p supply present).toBounds.frame valid align
  exact ⟨frame,(Advance.unclaimed p supply frame).mp ⟨j,present,valid⟩⟩

namespace Candidate

theorem ram (h : Candidate b c a) : b.ram.contains a 4096 := h.unclaimed.ram

theorem location (h : Candidate b c a) (p : Plan b) :
    a.toNat + 4096 ≤ Bare.entryPC.toNat ∨ (table b).toNat ≤ a.toNat := by
  have order := p.layout.kernel
  have eq : (layoutFor b).kernelStart = Bare.entryPC.toNat := by kernel_rfl
  have finish : (layoutFor b).kernelEnd = (table b).toNat := p.base.symm
  have away : table b ≤ Bare.entryPC ∨ table b ≤ a ∨
      a.toNat + 4096 ≤ Bare.entryPC.toNat := h.unclaimed.kernel
  rw [BitVec.le_def,BitVec.le_def] at away
  omega

theorem owned (h : Candidate b c a) (p : Plan b) (supply : Captured.Supply b c r)
    (low : Bare.entryPC.toNat ≤ a.toNat) : available r.free a 4096 := by
  have loc := h.location p
  have above : (table b).toNat ≤ a.toNat := by omega
  have lo : c.low.tail ≤ table b ∨ c.low.tail ≤ a ∨
      a.toNat + 4096 ≤ (table b).toNat := h.unclaimed.low
  have hi : c.high.tail ≤ highStart (layoutFor b) ∨ c.high.tail ≤ a ∨
      a.toNat + 4096 ≤ (highStart (layoutFor b)).toNat := h.unclaimed.high
  simp only [BitVec.le_def] at lo hi
  have gap := p.layout.blob
  have dt := h.unclaimed.dtb
  obtain ⟨_,_,_,start,finish⟩ := Mark.positions p
  simp only [Mark.clearPage,BitVec.le_def,start,finish] at dt
  have enough : b.dtbStart + b.dtbBytes ≤ (layoutFor b).dtbEnd := by
    change b.dtbStart + b.dtbBytes ≤ b.dtbStart + RegionLayout.pageBytes b.dtbBytes
    unfold RegionLayout.pageBytes
    omega
  have base : b.dtbStart = (layoutFor b).dtbStart := rfl
  intro pos lower upper
  exact supply.spare.free pos (by omega) (by omega) (by omega)

/-- The reset and supervisor entry contracts both cut the firmware
interval from the physical pool. Membership in a buddy bucket does
not, by itself, grant these bytes to the caller. -/
theorem classify (h : Candidate b c a) (p : Plan b) (supply : Captured.Supply b c r) :
    (a.toNat + 4096 ≤ Bare.entryPC.toNat ∧ ¬ available Input.kernelRAM.free a 4096) ∨
      ((table b).toNat ≤ a.toNat ∧ available r.free a 4096) := by
  rcases h.location p with low | high
  · refine Or.inl ⟨low,?_⟩
    intro bytes
    have first := bytes a.toNat (Nat.le_refl _) (by omega)
    have contradiction : a.toNat < 0 ∨ 0 + Bare.entryPC.toNat ≤ a.toNat := first.2
    omega
  refine Or.inr ⟨high,h.owned p supply ?_⟩
  have start : (layoutFor b).kernelStart = Bare.entryPC.toNat := by kernel_rfl
  have finish : (layoutFor b).kernelEnd = (table b).toNat := p.base.symm
  have order := p.layout.kernel
  omega

theorem mapped (h : Candidate b c a) (valid : b.Valid) (geo : Geometry.Suitable b)
    (before : a.toNat < b.dtbStart ∨ b.ram.limit ≤ linearLimit) :
    a.toNat + 4096 ≤ linearLimit := by
  rcases before with lt | small
  · have cap : Geometry.minimum b ≤ b.ram.size := geo.capacity
    have bound : b.dtbStart + b.dtbBytes ≤ 2^39 := by
      unfold Geometry.minimum at cap
      split at cap
      · assumption
      omega
    have start : b.dtbStart % 4096 = 0 := by
      have base := valid.basePage
      have size := valid.sizePage
      have blob := valid.aligned
      unfold BootConfig.dtbStart RamBank.limit
      omega
    have align := h.frame.aligned
    unfold linearLimit
    omega
  exact Nat.le_trans h.ram.2 small

theorem prepare {s : State} {sp : PAddr} (h : Candidate b c a) (args : Args s a sp)
    (bound : a.toNat + 4096 ≤ linearLimit) : Prepared b.ram s a sp :=
  ⟨args,⟨h.ram,bound,by have := h.frame.aligned; omega,by decide,by decide⟩,h.frame.aligned⟩

end Candidate
end M0.Runtime.Kspace.Table.Clear
