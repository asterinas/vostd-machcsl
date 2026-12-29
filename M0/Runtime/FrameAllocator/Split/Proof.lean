import M0.Code.Advance
import M0.Code.Project
import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.Split.Spec
import M0.Runtime.Metadata.Unused.Check
import Batteries.Tactic.OpenPrivate

/-! Execute the two alignment tests, the nonempty branch, the mask
construction and the load of the De Bruijn multiplier. -/
namespace M0.Runtime.FrameAllocator.Split
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (Read core branch load)
open private shift from M0.Runtime.Metadata.Unused.Check

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s : State} {lo bytes : PAddr}

def slots : Stores := [(Add.sp+16,0),(Add.sp+8,Buddy.base)]

def tested (s : State) := s.set 10 0

theorem testRun (h : Ready s lo bytes) :
    Early.run entry s (align ++ testSize) imageBank = some (savePC,tested s) := by
  have aligned : s.regs.get 9 <<< 52 = 0 := by rw [h.base]; exact shift h.range.aligned
  have full : (4095 : PAddr) &&& s.regs.get 8 = 0 := by
    rw [h.size,BitVec.and_comm]
    exact Unused.pageBits h.range.multiple
  have nz : bcond .BEQ (s.regs.get 8) 0 = false := by
    have positive := h.range.positive
    rw [h.size]
    simp [bcond]
    intro eq
    rw [eq] at positive
    exact (by decide : ¬4096 ≤ (0 : PAddr).toNat) positive
  apply Instruction.link (ops :=
    [⟨entry,(rv_next% entry [1]),.core (.simple (.slli 10 9 52))⟩,
     ⟨(rv_next% entry [1]),(rv_next% entry [2]),.core (.simple (.branch .BEQ 10 0 0x1e6a))⟩,
     ⟨testPC,(rv_next% testPC [1]),.core (.simple (.lui 10 1))⟩,
     ⟨(rv_next% testPC [1]),(rv_next% testPC [2]),.core (.simple (.addi 10 10 0xfff))⟩,
     ⟨(rv_next% testPC [2]),(rv_next% testPC [3]),.core (.simple (.and 10 10 8))⟩,
     ⟨(rv_next% testPC [3]),(rv_next% testPC [4]),.core (.simple (.branch .BNE 10 0 0x1b0))⟩,
     ⟨(rv_next% testPC [4]),savePC,.core (.simple (.branch .BEQ 8 0 0x152))⟩]) (by kernel_rfl)
  erw [Segment.shl 0 (by exact aligned),branch (dest := testPC) true
    (by decide +kernel) (by rfl) (by kernel_rfl),core 10 4096,core 10 4095,
    Segment.mask 0 (by exact full),branch (dest := (rv_next% testPC [142])) false
      (by decide +kernel) (by rfl) (by kernel_rfl),branch (dest := (rv_next% testPC [111])) false
      (by decide +kernel) (by exact nz) (by kernel_rfl)]
  simp only [RegMap.set_set_same]
  rfl

def spilled (s : State) : State := ⟨(tested s).regs,put (physical (Add.sp+16)) 8 0 s.mem⟩

theorem saveRun (h : Ready s lo bytes) :
    Early.run savePC (tested s) save imageBank = some (setupPC,spilled s) := by
  apply Instruction.link (ops := [⟨savePC,setupPC,.store .sd 2 18 16⟩]) (by kernel_rfl)
  erw [Segment.save (StackStores.ready slots h.space) (by exact congrArg (· + 16) h.sp)
    (by exact h.disabled)]
  rfl

def constant (s : State) : State :=
  let u := (((((s.set 20 1).set 10 0x55555000).set 21 0x100000000).set 23 0x55555555).set 21 Buddy.bias)
  let v := ((((u.set 10 0x5555555500000000).set 12 0x33333000).set 23 Buddy.mask1).set 24 0x33333333)
  let w := ((((v.set 10 0x3333333300000000).set 12 0x0f0f1000).set 24 Buddy.mask2).set 25 0x0f0f0f0f)
  let x := ((((w.set 10 0x0f0f0f0f00000000).set 12 0x01010000).set 25 Buddy.mask4).set 18 0x01010101)
  ((x.set 10 0x0101010100000000).set 12 (PcRel.upper (rv_pc% KA.addFreeMemory [68]) Buddy.factorVA)).set 13 (PcRel.upper (rv_pc% KA.addFreeMemory [69]) Buddy.base)

theorem setupRun (s : State) :
    Early.run setupPC s setup imageBank = some (readPC,constant s) := by kernel_rfl

def configured (s : State) :=
  let u := constant (spilled s)
  (((u.set 27 Buddy.factor).set 18 Buddy.sumBytes).set 9 Buddy.base).set 22 Buddy.lock

theorem configRun (h : Ready s lo bytes) :
    Early.run readPC (constant (spilled s)) configure imageBank =
      some (basePC,configured s) := by
  have word : Read imageBank (spilled s).mem Buddy.factorVA 8 Buddy.factor :=
    ⟨by decide +kernel,other h.multiplier (by decide +kernel) 0⟩
  apply Instruction.link (ops := rv_ops% configure) (by kernel_rfl)
  erw [load (op := .ld) word
      (by change PcRel.upper (rv_pc% KA.addFreeMemory [68]) Buddy.factorVA +
        BitVec.signExtend 64 (PcRel.lo12 (rv_pc% KA.addFreeMemory [68]) Buddy.factorVA) = _; decide +kernel),
    core 18 Buddy.sumBytes,core 9 Buddy.base,core 22 Buddy.lock]
  rfl

def started (s : State) : State :=
  ⟨(((configured s).regs).set 9 Buddy.set).set 19 2,install s.mem slots⟩

theorem startRun (h : Ready s lo bytes) :
    Early.run basePC (configured s) start imageBank = some (loopPC,started s) := by
  apply Instruction.link (ops :=
    [⟨basePC,(rv_next% basePC [1]),.store .sd 2 9 8⟩,
     ⟨(rv_next% basePC [1]),(rv_next% basePC [2]),.core (.simple (.addi 9 9 16))⟩,
     ⟨(rv_next% basePC [2]),(rv_next% basePC [3]),.core (.simple (.addi 19 0 2))⟩,
     ⟨(rv_next% basePC [3]),(rv_next% basePC [4]),.jump 0 32⟩]) (by kernel_rfl)
  erw [Segment.save (StackStores.ready slots h.space).tail (by exact congrArg (· + 8) h.sp),
    core 9 Buddy.set,core 19 2,Steps.jump loopPC]
  rfl

theorem run (h : Ready s lo bytes) :
    Early.run entry s sites imageBank = some (loopPC,started s) := by
  exact Early.run_chain
    (Early.run_chain (Early.run_chain (Early.run_chain (testRun h) (saveRun h))
      (setupRun _)) (configRun h)) (startRun h)

theorem postOf (h : Ready s lo bytes) : Post s (started s) lo bytes := by
  have ready := StackStores.ready slots h.space
  have separate : (slots.map Prod.fst).Pairwise disjoint := by decide +kernel
  exact ⟨⟨⟨h.sp,h.gp,h.size,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.arg⟩,
    (StackStores.read ready separate 0 (Add.sp+16) 0).2,
    (StackStores.read ready separate 1 (Add.sp+8) Buddy.base).2,
    StackStores.footprint _ slots _ _⟩

end M0.Runtime.FrameAllocator.Split
