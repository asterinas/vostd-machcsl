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

def pairOps : List Instruction :=
  let p := recordPC
  [⟨p,p+4,.core (.simple (.auipc 12 0xfffff))⟩,
   ⟨p+4,p+6,.store .sd 2 13 16⟩,
   ⟨p+6,p+8,.store .sd 2 14 24⟩,
   ⟨p+8,p+12,.core (.simple (.addi 12 12 0xcc8))⟩,
   ⟨p+12,p+14,.core (.simple (.addi 13 2 16))⟩,
   ⟨p+14,p+18,.core (.simple (.auipc 14 7))⟩,
   ⟨p+18,p+22,.core (.simple (.addi 14 14 0x226))⟩,
   ⟨p+22,p+24,.store .sd 2 11 40⟩,
   ⟨p+24,p+26,.store .sd 2 12 48⟩,
   ⟨p+26,p+28,.store .sd 2 13 56⟩,
   ⟨p+28,p+30,.store .sd 2 14 64⟩,
   ⟨p+30,p+34,.core (.simple (.auipc 11 7))⟩,
   ⟨p+34,p+36,.core (.simple (.addi 12 2 32))⟩,
   ⟨p+36,p+40,.core (.simple (.addi 11 11 0x20c))⟩,
   ⟨p+40,p+44,.core (.simple (.auipc 13 0x2c))⟩,
   ⟨p+44,p+46,.store .sd 2 12 72⟩,
   ⟨p+46,p+48,.store .sd 2 11 80⟩,
   ⟨p+48,p+52,.core (.simple (.addi 8 13 0xea4))⟩,
   ⟨p+52,p+56,.load .lb 11 8 0⟩,
   ⟨p+56,p+60,.core (.fence 0 2 3 0 0)⟩,
   ⟨p+60,csrPC,.core (.simple (.branch .BNE 11 10 0x74))⟩]

theorem pairsDecoded : pairs.map Site.instruction = pairOps := by kernel_rfl

def layout (d : Place) : Stores :=
  [(d.stack+16,1),(d.stack+24,0),(d.stack+40,d.stack+15),(d.stack+48,argLevel),
   (d.stack+56,d.stack+16),(d.stack+64,argName),(d.stack+72,d.stack+32),(d.stack+80,argData)]

def built (d : Place) (r : RegMap) :=
  let p := recordPC
  let q := ((r.set 12 (p+(-0x1000))).set 12 argLevel).set 13 (d.stack+16)
  let a := (q.set 14 (p+14+0x7000)).set 14 argName
  let b := ((a.set 11 (p+30+0x7000)).set 12 (d.stack+32)).set 11 argData
  ((b.set 13 (p+40+0x2c000)).set 8 KA.serialPort).set 11 2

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
  erw [PadIntegral.core 12 (recordPC+(-0x1000)),
    Segment.save slots (congrArg (·+16) sp) (by exact one),
    Segment.save slots.tail (congrArg (·+24) sp) (by exact zero),
    Steps.addi argLevel (by change recordPC+(-0x1000)+BitVec.signExtend 64 (0xcc8#12) = _; decide +kernel),
    Steps.addi (d.stack+16) (congrArg (·+16) sp),
    PadIntegral.core 14 (recordPC+14+0x7000), Steps.addi argName (by
      change recordPC+14+0x7000+BitVec.signExtend 64 (0x226#12) = _; decide +kernel),
    Segment.save slots.tail.tail (congrArg (·+40) sp) (by exact level),
    Segment.save slots.tail.tail.tail (congrArg (·+48) sp),
    Segment.save slots.tail.tail.tail.tail (congrArg (·+56) sp),
    Segment.save slots.tail.tail.tail.tail.tail (congrArg (·+64) sp),
    PadIntegral.core 11 (recordPC+30+0x7000),Steps.addi (d.stack+32) (congrArg (·+32) sp),
    Steps.addi argData (by change recordPC+30+0x7000+BitVec.signExtend 64 (0x20c#12) = _; decide +kernel),
    PadIntegral.core 13 (recordPC+40+0x2c000),
    Segment.save slots.tail.tail.tail.tail.tail.tail (congrArg (·+72) sp),
    Segment.save slots.tail.tail.tail.tail.tail.tail.tail (congrArg (·+80) sp),
    Steps.addi KA.serialPort (by
      change recordPC+40+0x2c000+BitVec.signExtend 64 (0xea4#12) = _; decide +kernel),
    PadIntegral.load (op := .lb) port (by change KA.serialPort+0 = _; decide +kernel)]
  rw [execute,ite_eq_left rfl]
  change execute imageBank (recordPC+60) ⟨built d r,install m (layout d)⟩
    [⟨recordPC+60,csrPC,.core (.simple (.branch .BNE 11 10 0x74))⟩] = _
  erw [PadIntegral.branch (dest := KA.writeLog+0xf6) false (by decide +kernel)
    (by change bcond .BNE 2 (r.get 10) = false; rw [two]; rfl) (by decide +kernel)]
  rfl

end M0.Runtime.FrameAllocator.WriteLog
