import M0.Runtime.Kspace.Pool.Transfer.Caller.Select

/-! The range check prevents an oversized shift. The physical block
alignment makes the remainder zero, and the masked subtraction
computes the logarithm of the number of order-17 chunks. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {α : Type} {w : Model α} {x : α} {r : RegMap} {s : State} {d k : Nat}
    {a : PAddr}

theorem alignedMask (small : k < 32) (aligned : a.toNat % Buddy.chunkBytes k = 0) :
    (Buddy.size k + (-1)) &&& a = 0 := by
  have pos : (1 : PAddr) ≤ Buddy.size k := by
    rw [BitVec.le_def,Buddy.size_nat small]
    exact (by decide +kernel : ∀ i : Fin 32, 1 ≤ Buddy.chunkBytes i.val) ⟨k,small⟩
  have power : Buddy.chunkBytes k = 2^(k+12) := by rw [Nat.pow_add]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.and_comm,BitVec.toNat_and,BitVec.add_neg_eq_sub,BitVec.toNat_sub_of_le pos,
    Buddy.size_nat small,power,show (1 : PAddr).toNat = 1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    ← power,aligned]
  rfl

theorem andi {bank : RamBank} {pc npc : PAddr} {m : Memory} {ops : List Instruction}
    {rs rd : BitVec 5} {imm : BitVec 12}
    (value : PAddr) (eq : r.get rs &&& imm.signExtend 64 = value) (nz : rd ≠ 0 := by decide) :
    Instruction.execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.andi rd rs imm)⟩ :: ops) =
      Instruction.execute bank npc ⟨r.set rd value,m⟩ ops := by
  apply PadIntegral.core
  simp only [Action.compute,checkedWrite,applyWord_eq,ite_eq_left nz,eq]

def loaded (s : State) (k : Nat) := ((s.set 10 (ord k)).set 11 51).set 11 4096
def shifted (s : State) (k : Nat) := (loaded s k).set 10 (Buddy.size k)

def prepared (s : State) (d k : Nat) : State :=
  let u := ((shifted s k).set 10 (Buddy.size k + (-1))).set 10 0
  let v := ((u.set 10 (ord k + 47)).set 9 (ord (k-17))).set 19 1
  ⟨v.regs.set 20 (Buddy.size 17),put (physical (frame (Stack.addr d))) 8 0 s.mem⟩

theorem largeRun (h : Accepted w x d k r s a) (small : k < 32) :
    Early.run largePC s large imageBank = some (shiftPC,loaded s k) := by
  have mask : s.regs.get 9 &&& 63 = ord k := by
    rw [h.order]
    exact (by decide +kernel : ∀ i : Fin 32, ord i.val &&& 63 = ord i.val) ⟨_,small⟩
  have fits : bcond .BLTU 51 (ord k) = false := by
    rw [bcond,BitVec.ult_eq_decide,decide_eq_false_iff_not,ord_nat (by omega)]
    change ¬51 < k
    omega
  apply Instruction.link (ops := rv_ops% large) (by kernel_rfl)
  erw [andi (ord k) (by exact mask),PadIntegral.literal 51,
    PadIntegral.branch (dest := rv_pc% KA.balanceToLocal [90])
      false (by decide +kernel) (by exact fits) (by kernel_rfl),PadIntegral.core 11 4096]
  rfl

theorem alignRun (h : Accepted w x d k r s a) (room : Room w.reserve d k)
    (small : k < 32) (big : 18 ≤ k) (aligned : a.toNat % Buddy.chunkBytes k = 0) :
    Early.run alignPC (shifted s k) align imageBank = some (loopPC,prepared s d k) := by
  have mask : (Buddy.size k + (-1)) &&& s.regs.get 18 = 0 := by
    rw [h.addr]; exact alignedMask small aligned
  have addr : s.regs.get 2 + 0 = frame (Stack.addr d) := by rw [h.stack]; exact BitVec.add_zero _
  have dec : (ord k + 47) &&& 63 = ord (k-17) :=
    (by decide +kernel : ∀ i : Fin 32, 18 ≤ i.val →
      (ord i.val + 47) &&& 63 = ord (i.val-17)) ⟨k,small⟩ big
  apply Instruction.link (ops := rv_ops% align) (by kernel_rfl)
  unfold shifted State.set
  erw [Steps.addi (Buddy.size k + (-1)),Segment.mask 0 (by exact mask),
    Segment.store (op := .sd) room.frame.scratch (h.space room.frame.covered) 0
      (by exact addr),
    PadIntegral.branch (dest := rv_pc% KA.balanceToLocal [81])
      false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
    Steps.addi (ord k + 47) (by exact congrArg (· + 47) h.order),
    andi (ord (k-17)) (by exact dec),PadIntegral.literal 1,PadIntegral.core 20 (Buddy.size 17)]
  rfl

end M0.Runtime.Kspace.Pool.Transfer.Caller
