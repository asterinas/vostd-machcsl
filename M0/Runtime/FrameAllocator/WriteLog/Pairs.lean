import M0.Code.Advance
import M0.Code.Project
import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.WriteLog.Pick

/-! Form the three formatter arguments. The byte read from the serial
state must use the same word as the following lock operation. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open FrameMeta (csrPC setupPC shiftPC formatPC)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def pairOps : List Instruction := rv_ops% pairs

theorem pairsDecoded : pairs.map Site.instruction = pairOps := by kernel_rfl

def layout (d : Place) : Stores :=
  [(d.stack+16,1),(d.stack+24,0),(d.stack+40,d.stack+15),(d.stack+48,KA.fmtLevel),
   (d.stack+56,d.stack+16),(d.stack+64,KA.fmtName),(d.stack+72,d.stack+32),(d.stack+80,KA.fmtArgs)]

def built (d : Place) (r : RegMap) :=
  let p := recordPC
  let q := ((r.set 12 (PcRel.upper p KA.fmtLevel)).set 12 KA.fmtLevel).set 13 (d.stack+16)
  let a := (q.set 14 (PcRel.upper (p+14) KA.fmtName)).set 14 KA.fmtName
  let b := ((a.set 11 (PcRel.upper (p+30) KA.fmtArgs)).set 12 (d.stack+32)).set 11 KA.fmtArgs
  ((b.set 13 (PcRel.upper (p+40) KA.serialPort)).set 8 KA.serialPort).set 11 2

variable {s : State} {m : Memory} {r : RegMap} {lo hi : PAddr}

theorem pairRun (d : Place) (space : Walk.StackSpace m) (serial : Word m Rust.serialPA 1 2)
    (sp : r.get 2 = d.stack) (two : r.get 10 = 2) (level : r.get 11 = d.stack+15)
    (one : r.get 13 = 1) (zero : r.get 14 = 0) :
    Early.run recordPC ⟨r,m⟩ pairs imageBank =
      some (csrPC,⟨built d r,install m (layout d)⟩) := by
  have slots := StackStores.ready (layout d) space (by cases d <;> kernel_rfl)
  have sound := StackStores.footprint m (layout d) (physical (d.stack+16)) 72
    (by cases d <;> kernel_rfl)
  have port : Read imageBank (install m (layout d)) KA.serialPort 1 2 :=
    ⟨by decide +kernel,sound.keep serial (by cases d <;> decide +kernel)⟩
  apply Instruction.link pairsDecoded
  unfold pairOps
  unfold layout at slots
  erw [PadIntegral.core 12 (PcRel.upper recordPC KA.fmtLevel),
    Segment.save slots (congrArg (·+16) sp) (by exact one),
    Segment.save slots.tail (congrArg (·+24) sp) (by exact zero),
    Steps.addi KA.fmtLevel
      (by change PcRel.upper recordPC KA.fmtLevel +
        BitVec.signExtend 64 (PcRel.lo12 recordPC KA.fmtLevel) = _; decide +kernel),
    Steps.addi (d.stack+16) (congrArg (·+16) sp),
    PadIntegral.core 14 (PcRel.upper (rv_next% recordPC [5]) KA.fmtName), Steps.addi KA.fmtName
      (by change PcRel.upper (rv_next% recordPC [5]) KA.fmtName +
        BitVec.signExtend 64 (PcRel.lo12 (rv_next% recordPC [5]) KA.fmtName) = _; decide +kernel),
    Segment.save slots.tail.tail (congrArg (·+40) sp) (by exact level),
    Segment.save slots.tail.tail.tail (congrArg (·+48) sp),
    Segment.save slots.tail.tail.tail.tail (congrArg (·+56) sp),
    Segment.save slots.tail.tail.tail.tail.tail (congrArg (·+64) sp),
    PadIntegral.core 11 (PcRel.upper (rv_next% recordPC [11]) KA.fmtArgs),Steps.addi (d.stack+32) (congrArg (·+32) sp),
    Steps.addi KA.fmtArgs
      (by change PcRel.upper (rv_next% recordPC [11]) KA.fmtArgs +
        BitVec.signExtend 64 (PcRel.lo12 (rv_next% recordPC [11]) KA.fmtArgs) = _; decide +kernel),
    PadIntegral.core 13 (PcRel.upper (rv_next% recordPC [14]) KA.serialPort),
    Segment.save slots.tail.tail.tail.tail.tail.tail (congrArg (·+72) sp),
    Segment.save slots.tail.tail.tail.tail.tail.tail.tail (congrArg (·+80) sp),
    Steps.addi KA.serialPort
      (by change PcRel.upper (rv_next% recordPC [14]) KA.serialPort +
        BitVec.signExtend 64 (PcRel.lo12 (rv_next% recordPC [14]) KA.serialPort) = _; decide +kernel),
    PadIntegral.load (op := .lb) port (by change KA.serialPort+0 = _; decide +kernel)]
  rw [execute,ite_eq_left rfl]
  change execute imageBank (rv_next% recordPC [20]) ⟨built d r,install m (layout d)⟩
    [⟨(rv_next% recordPC [20]),csrPC,.core (.simple (.branch .BNE 11 10 0x74))⟩] = _
  erw [PadIntegral.branch (dest := (rv_pc% KA.writeLog [81])) false (by decide +kernel)
    (by change bcond .BNE 2 (r.get 10) = false; rw [two]; rfl) (by decide +kernel)]
  rfl

end M0.Runtime.FrameAllocator.WriteLog
