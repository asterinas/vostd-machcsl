import M0.Runtime.Kspace.Table.Cursor.Child.Spec

/-! The child test compares bits 38:30 of the first and last bytes. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

open PadIntegral (branch)
open Pool.Transfer.Caller (andi)

def slotAt (k : Nat) (v : PAddr) := v.toNat / 2^k % 512

theorem slotAtLt (k : Nat) (v : PAddr) : slotAt k v < 512 := Nat.mod_lt _ (by decide)

theorem indexAt (k : Nat) (v : PAddr) :
    (v >>> k) &&& 511 = BitVec.ofNat 64 (slotAt k v) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  change (v.toNat / 2^k &&& (2^9-1)) = slotAt k v % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by have := slotAtLt k v; omega : slotAt k v < 2^64)]
  rfl

theorem slotLt (v : PAddr) : slot v < 512 := slotAtLt 30 v

theorem index (v : PAddr) :
    (v >>> 30) &&& 511 = BitVec.ofNat 64 (slot v) := indexAt 30 v

theorem scale {j : Nat} (_h : j < 512) :
    Enter.ord j <<< 3 = Enter.offset j := by
  apply BitVec.eq_of_toNat_eq
  rw [Enter.ord,Enter.offset,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

def compared (s : State) (lo hi : PAddr) :=
  let q := ((s.set 10 24).set 10 27).set 10 30
  let q := (q.set 11 (lo >>> 30)).set 10 ((hi + (-1)) >>> 30)
  (q.set 18 (BitVec.ofNat 64 (slot lo))).set 10 (BitVec.ofNat 64 (slot (hi + (-1))))

theorem differsAt (k : Nat) (v w : PAddr) :
    bcond .BNE (BitVec.ofNat 64 (slotAt k v)) (BitVec.ofNat 64 (slotAt k w)) = decide (slotAt k v ≠ slotAt k w) := by
  apply Bool.eq_iff_iff.mpr
  change (BitVec.ofNat 64 (slotAt k v) != BitVec.ofNat 64 (slotAt k w)) = true ↔ _
  rw [bne_iff_ne,decide_eq_true_eq]
  have hi := slotAtLt k v
  have hi' := slotAtLt k w
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem differs (v w : PAddr) :
    bcond .BNE (BitVec.ofNat 64 (slot v)) (BitVec.ofNat 64 (slot w)) = decide (slot v ≠ slot w) := differsAt 30 v w

theorem compareRun (h : Ready s a lo hi) :
    Early.run entry s compare imageBank =
      some (if slot lo = slot (hi+(-1)) then samePC else Lock.entry,compared s lo hi) := by
  have start : s.regs.get 19 = lo := h.start
  have last : s.regs.get 24 = hi + (-1) := h.last
  apply Instruction.link (ops := rv_ops% compare) (by kernel_rfl)
  erw [Segment.shl 24 (by change s.regs.get 27 <<< 3 = _; rw [h.level]; rfl),
    Segment.add 27 (by change 24 + s.regs.get 27 = _; rw [h.level]; rfl),Steps.addi 30,
    Steps.alu (lo >>> 30) (by rw [← start]; rfl),
    Steps.alu ((hi + (-1)) >>> 30) (by rw [← last]; rfl),
    andi (BitVec.ofNat 64 (slot lo)) (by exact index lo),
    andi (BitVec.ofNat 64 (slot (hi + (-1)))) (by exact index _),
    branch (dest := Lock.entry) (decide (slot lo ≠ slot (hi + (-1)))) (by decide +kernel)
      (by exact differs _ _) (by kernel_rfl)]
  by_cases eq : slot lo = slot (hi + (-1))
  · rw [ite_eq_left eq,decide_eq_false (fun (bad : slot lo ≠ slot (hi + (-1))) => bad eq)]
    rfl
  rw [ite_eq_right eq,decide_eq_true (show slot lo ≠ slot (hi + (-1)) from eq)]
  rfl

theorem skip (s : State) (lo hi : PAddr) : Probed s (compared s lo hi) lo false := by
  refine ⟨?_,rfl,by simp⟩
  intro k leave
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at leave
  obtain ⟨l,r,_,_,i,_⟩ := leave
  simp only [compared,State.set,RegMap.get,RegMap.set,ite_eq_right l,ite_eq_right r,ite_eq_right i]


end M0.Runtime.Kspace.Table.Cursor.Child
