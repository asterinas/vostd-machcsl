import MachCSL.WpShiftLeft
import M0.Runtime.FrameAllocator.Buddy.Range
namespace M0.Runtime.FrameAllocator.Buddy
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Iris

def size (k : Nat) := BitVec.ofNat 64 (chunkBytes k)
theorem size_nat {k : Nat} (small : k < 32) : (size k).toNat = chunkBytes k := by
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 32 by omega)
  rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold chunkBytes
  omega
theorem shift_eq {k : Nat} (small : k < 32) :
    (4096 : PAddr) <<< Sail.BitVec.extractLsb (BitVec.ofNat 64 k) 5 0 = size k :=
  (by decide +kernel : ∀ i : Fin 32,
    (4096 : PAddr) <<< Sail.BitVec.extractLsb (BitVec.ofNat 64 i.val) 5 0 = size i.val) ⟨k,small⟩
theorem shift [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (pc : PAddr) (d : Reg) (row : Row)
    {s : State} {k : Nat} (base : s.regs.get 10 = 4096)
    (amount : s.regs.get 12 = BitVec.ofNat 64 k) (small : k < 32)
    (op : row.op.ast = .RTYPE (.Regidx 12, .Regidx 10, .Regidx d, .SLL) := by rfl)
    (loc : CodeRange pc 4 := by decide +kernel) (hd : d ≠ 0 := by decide)
    (nextPC : row.npc pc = pc + 4 := by decide +kernel) :
    Binary.path phys K cpu cfg pc (s.own cpu) [(pc,row)] (pc+4) ((s.set d (size k)).own cpu) := by
  have move := execSpecF_sll (GF := GF) cpu (DFrac.own 1) cfg pc (pc+4) d 10 12 hd s.regs
  rw [← op,base,amount,shift_eq small] at move
  refine access.step hc ?_ (Binary.done cpu _ _ _) (loc.start (by decide))
  rw [nextPC]
  exact (move.frame (Early.owns s.mem)).frameL _
end M0.Runtime.FrameAllocator.Buddy
