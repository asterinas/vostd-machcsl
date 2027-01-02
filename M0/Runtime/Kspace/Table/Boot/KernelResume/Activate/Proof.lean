import M0.Runtime.Kspace.Table.Boot.KernelResume.Activate.Claim
import M0.Runtime.PadIntegral.Bitwise

/-! Recover the physical address from the 64-byte descriptor, prove
the 56-bit test succeeds, and build Sv48 with ASID zero. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode
open KernelFields (tableVA tablePA)
open FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable {b : BootConfig} {t : State} {a n : PAddr}

def tested (b : BootConfig) (t : State) (a n : PAddr) :=
  ((claimed b t a n).set 13 (-1)).set 13 maximum

def decoded (b : BootConfig) (t : State) (a n : PAddr) :=
  let s := (tested b t a n).set 10 (Slot.va a 0 >>> 6)
  let s := (s.set 10 (Pool.Finish.Drop.offset a)).set 11 ((1 : PAddr) <<< 51)
  ((s.set 10 a).set 11 0).set 10 (a >>> 12)

def modeMask : PAddr := (-7 : PAddr) <<< 60

def packed (b : BootConfig) (t : State) (a n : PAddr) :=
  (((decoded b t a n).set 12#5 (-7)).set 12#5 modeMask).set 10#5 (satp a)

theorem checkRun (b : BootConfig) (t : State) (a n : PAddr) :
    Early.run testPC (claimed b t a n) check imageBank =
      some (if n < maximum then addressPC else overflowPC,tested b t a n) := by
  have cond : bcond .BGEU n maximum = !(decide (n < maximum)) := by
    simp only [bcond,BitVec.ult_eq_decide,BitVec.lt_def]
  have half : ((-1) : PAddr) >>> 1 = maximum := by decide +kernel
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [PadIntegral.literal (-1),Segment.shr maximum (by exact half),
    PadIntegral.branch (dest := overflowPC) (!(decide (n < maximum)))
      (by decide +kernel) (by exact cond) (by kernel_rfl)]
  by_cases good : n < maximum
  · rw [ite_eq_left good,decide_eq_true good]; rfl
  rw [ite_eq_right good,decide_eq_false good]; rfl

theorem bound (p : Plan b) (cov : Descriptor.covered b) (h : Slot.Frame b a) :
    a.toNat < 2^56 := by
  have top := Buddy.limit p cov
  have hi : a.toNat < b.limit.toNat := h.upper
  rw [show b.limit.toNat = b.ram.limit from Nat.mod_eq_of_lt p.top.2] at hi
  omega

theorem addressRun (h : Ready b t a n) (top : a.toNat < 2^56) :
    Early.run addressPC (tested b t a n) address imageBank = some (packPC,decoded b t a n) := by
  have offset : (Slot.va a 0 >>> 6) <<< 12 = Pool.Finish.Drop.offset a := by
    rw [show Slot.va a 0 = Unused.cursor a from BitVec.add_zero _]
    rfl
  have high : a >>> 56 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt top]
    rfl
  apply Instruction.link (ops := rv_ops% address) (by kernel_rfl)
  erw [Segment.shr (Slot.va a 0 >>> 6) (by change t.regs.get 10 >>> 6 = _; rw [h.root]),
    Segment.shl (Pool.Finish.Drop.offset a) (by exact offset),
    Segment.shl ((1 : PAddr) <<< 51) (by change t.regs.get 11 <<< 51 = _; rw [h.inc]),
    Segment.add a (by exact Pool.Finish.Drop.physicalAddress h.frame.aligned),
    Segment.shr 0 (by exact high),Segment.shr (a >>> 12),
    PadIntegral.branch (dest := rv_pc% KA.activateKernelTable [38]) false
      (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem encode (top : a.toNat < 2^56) :
    (a >>> 12) ||| 0x9000000000000000 = satp a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,Nat.or_comm,satp,PagingMode.satp,BitVec.toNat_append,Tree.ppn,
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      omega)]
  rfl

theorem packRun (b : BootConfig) (t : State) (n : PAddr) (top : a.toNat < 2^56) :
    Early.run packPC (decoded b t a n) pack imageBank = some (satpPC,packed b t a n) := by
  have neg : BitVec.signExtend 64 (-7 : BitVec 12) = (-7 : PAddr) := by decide +kernel
  have mask : modeMask = 0x9000000000000000 := by decide +kernel
  have merged (r : RegMap) (lo : r.get 10 = a >>> 12)
      (hi : r.get 12 = modeMask) : r.get 10 ||| r.get 12 = satp a := by
    rw [lo,hi,mask,encode top]
  apply Instruction.link (ops := rv_ops% pack) (by kernel_rfl)
  erw [PadIntegral.literal (-7) (by exact neg),Segment.shl modeMask,
    PadIntegral.combine (satp a) (by exact merged _ rfl rfl)]
  simp only [Instruction.execute,packed,decoded,State.set]
  rfl

theorem execute (h : Ready b t a n) (top : a.toNat < 2^56) :
    Early.run addressPC (tested b t a n) tailSites imageBank = some (satpPC,packed b t a n) :=
  Early.run_chain (addressRun h top) (packRun b t n top)


end M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
