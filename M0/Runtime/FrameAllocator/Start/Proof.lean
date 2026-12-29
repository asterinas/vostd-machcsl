import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.Start.Spec
import M0.Runtime.Metadata.Mark.Start.Proof
import M0.Runtime.Metadata.StackStores
import Batteries.Tactic.OpenPrivate

/-! Check once publication and region capacity before computing the
end pointer. A zero count is legal here and reaches the end test. -/
namespace M0.Runtime.FrameAllocator.Start
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow M0.Regions.Normalize
open PadIntegral (Read branch core literal load move)
open Take (stack)
open Mark (cursor)
open private M0.Runtime.Metadata.Mark.Start.scale from M0.Runtime.Metadata.Mark.Start.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

private def zeroOps := rv_ops% zero
private def flagOps := rv_ops% flag
private def countOps := rv_ops% check
private def initOps := rv_ops% init
private def resumeOps := rv_ops% resume

def zeros : Stores := [(stack+64,0),(stack+72,0)]

def seeded (s : State) : State :=
  ⟨(s.regs.set 11 0x3000).set 10 KA.earlyInfo,install s.mem zeros⟩

def tested (r : RegMap) := ((r.set 11 (KA.earlyInfo+0x3000)).set 12 2).set 13 2
def measured (r : RegMap) (n : Nat) := ((tested r).set 11 (BitVec.ofNat 64 n)).set 12 513

def iter (r : RegMap) (n : Nat) :=
  let x := BitVec.ofNat 64 n
  let a := (((measured r n).set 5 (stack+48)).set 12 (x <<< 3)).set 11 (x <<< 4)
  let b := ((a.set 11 (BitVec.ofNat 64 (24*n))).set 25 (cursor 0)).set 9 (cursor n)
  let c := ((b.set 6 (stack+104)).set 7 (stack+216)).set 28 (stack+328)
  (((c.set 29 8).set 30 2).set 31 (stack+64)).set 1 6

variable {rs : List Region} {s : State}

theorem writes (s : State) : Writes s.mem (seeded s).mem (physical (stack+64)) 16 :=
  StackStores.footprint s.mem zeros (physical (stack+64)) 16

private theorem seed (h : Ready rs s) :
    Early.run entry s zero imageBank = some (flagPC,seeded s) ∧ ZeroPair (seeded s).mem := by
  have slots := StackStores.ready zeros h.space
  have sep : (zeros.map Prod.fst).Pairwise Borrow.disjoint := by decide +kernel
  refine ⟨Instruction.link (ops := zeroOps) (by kernel_rfl) ?_,
    StackStores.read slots sep 0 _ _,StackStores.read slots sep 1 _ _⟩
  unfold zeroOps
  unfold zeros at slots
  erw [core 11 0x3000,core 10 (PcRel.upper (rv_next% entry [1]) KA.earlyInfo),core 10 KA.earlyInfo,RegMap.set_set_same,
    Segment.save slots (congrArg (·+64) h.sp),Segment.save slots.tail (congrArg (·+72) h.sp)]
  rfl

private theorem readFlag (head : s.regs.get 11 + s.regs.get 10 = KA.earlyInfo+0x3000)
    (table : Mark.Table rs s.mem) :
    Early.run flagPC s flag imageBank = some (countPC,⟨tested s.regs,s.mem⟩) := by
  have word : Read imageBank s.mem (KA.earlyInfo+0x3070) 1 2 :=
    ⟨by decide +kernel,table.once⟩
  apply Instruction.link (ops := flagOps) (by kernel_rfl)
  unfold flagOps
  erw [Segment.add (KA.earlyInfo+0x3000) head,load (op := .lb) (x := 2) word,literal 2]
  rw [Instruction.execute,ite_eq_left rfl]
  rfl

private theorem afterCount (h : Mark.Table rs s.mem) :
    Early.run countPC ⟨tested s.regs,s.mem⟩ check imageBank =
      some (initPC,⟨measured s.regs rs.length,s.mem⟩) := by
  let n := BitVec.ofNat 64 rs.length
  have bound : rs.length ≤ 512 := h.fits
  have asNat : n.toNat = rs.length := Nat.mod_eq_of_lt (by omega)
  have short : bcond .BGEU n 513 = false := by
    simp only [bcond,BitVec.ult,asNat,show (513 : PAddr).toNat = 513 from rfl]
    simp [show rs.length < 513 by omega]
  have len : Read imageBank s.mem (KA.earlyInfo+0x3038) 8 n :=
    ⟨by decide +kernel,h.entries.1⟩
  apply Instruction.link (ops := countOps) (by kernel_rfl)
  unfold countOps
  erw [load (op := .ld) (x := n) len,literal 513,
    branch (dest := (rv_next% countPC [2])+0x2be) false (by decide +kernel) (by exact short) (by kernel_rfl)]
  rfl

private theorem initRun (h : Ready rs s) :
    Early.run initPC ⟨measured (seeded s).regs rs.length,(seeded s).mem⟩ init imageBank =
      some (resumePC,⟨iter (seeded s).regs rs.length,(seeded s).mem⟩) := by
  let n := BitVec.ofNat 64 rs.length
  apply Instruction.link (ops := initOps) (by kernel_rfl)
  unfold initOps
  erw [Steps.addi (stack+48) (by exact congrArg (·+48) h.sp),
    Segment.shl (n <<< 3),Segment.shl (n <<< 4),
    Segment.add (BitVec.ofNat 64 (24*rs.length)) (by
      exact M0.Runtime.Metadata.Mark.Start.scale _ h.table.fits),
    Steps.addi (cursor 0),Segment.add (cursor rs.length),
    Steps.addi (stack+104) (by exact congrArg (·+104) h.sp),
    Steps.addi (stack+216) (by exact congrArg (·+216) h.sp),
    Steps.addi (stack+328) (by exact congrArg (·+328) h.sp),
    literal 8,literal 2,Steps.addi (stack+64) (by exact congrArg (·+64) h.sp),literal 6]
  rfl

theorem resumeRun {j : Nat} (ptr : s.regs.get 25 = cursor j) :
    Early.run resumePC s resume imageBank =
      some (loopPC,⟨s.regs.set 10 (cursor j),s.mem⟩) := by
  apply Instruction.link (ops := resumeOps) (by kernel_rfl)
  unfold resumeOps
  erw [move (cursor j) ptr]
  rfl

theorem run (h : Ready rs s) :
    ∃ t, Early.run entry s sites imageBank = some (loopPC,t) ∧ Post rs s t := by
  obtain ⟨start,empty⟩ := seed h
  have published := h.table.keep (writes s)
  have flag := readFlag (s := seeded s) (BitVec.add_comm 0x3000 KA.earlyInfo) published
  have count := afterCount (s := seeded s) published
  have init := run_chain (run_chain (run_chain start flag) count) (initRun h)
  have first := resumeRun (s := ⟨iter (seeded s).regs rs.length,(seeded s).mem⟩) (j := 0) rfl
  exact ⟨_,run_chain init first,⟨h.sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,empty,writes s⟩

end M0.Runtime.FrameAllocator.Start
