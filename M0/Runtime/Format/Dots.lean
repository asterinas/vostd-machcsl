import M0.Code.Advance
import M0.Layout.DecodedAddress
import M0.Layout.PcRel
import M0.Runtime.PadIntegral.Return

/-! The successful first LowerHex return sends the literal two periods
to the same serial receiver. The pointer and length come from the linked
Range::fmt call site. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped M0.Bare FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def dotsText := rv_addr% KA.formatSnapshot [rv_next% rangePC [28],rv_next% rangePC [29]]
def dotsReturn := rv_next% rangePC [32]

structure Dots (img : Image) : Prop where
  first : Literal img dotsText 1 0x2e
  second : Literal img (dotsText+1) 1 0x2e

def dotsRegs (u : RegMap) :=
  let t := ((u.set 11 vtable).set 10 (KA.serialPort+2)).set 13 writerPC
  (((t.set 11 (PcRel.upper (rv_next% rangePC [28]) dotsText)).set 11 dotsText).set 12 2).set 1 dotsReturn

def afterDots (u : RegMap) (w : PAddr) :=
  sent (WriteStr.requestAt (dotsRegs u) dotsText 2 0x2e) (dotsText+2) w

structure RangeCaller (u : RegMap) (d : LogSite := .metadata) : Prop where
  ok : u.get 10 = 0
  sp : u.get 2 = (rangeSP d)
  fmt : u.get 8 = (innerSP d)
  arg : u.get 9 = (rangeAddr d)

variable {img : Image} {m : Memory} {u r : RegMap} {st : Bytes}

theorem dotsArgs (u : RegMap) (dots : Dots img) (ro : ReadOnly img (Node.Cpus.memory st m)) :
    WriteStr.Args Allocation.imageBank (Node.Cpus.memory st m) (dotsRegs u) [0x2e,0x2e] := by
  refine ⟨by kernel_rfl,?_⟩
  unfold WriteStr.limit
  rw [show (dotsRegs u).get 11 = dotsText by kernel_rfl,
    show (dotsRegs u).get 12 = 2 by kernel_rfl,BitVec.add_comm (2 : PAddr)]
  exact ⟨by decide +kernel,by decide +kernel,dots.first.word ro,
    by decide +kernel,by decide +kernel,dots.second.word ro,show dotsText+1+1 = dotsText+2 by kernel_rfl⟩

theorem dotsRun {d : LogSite} (caller : RangeCaller u d) (fields : LiveFields st d)
    (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory st m)) :
    Early.run (rv_next% rangePC [19]) (frame u st m) toDots Allocation.imageBank =
      some (writerPC,frame (dotsRegs u) st m) := by
  dsimp only [toDots,List.cons_append,List.nil_append]
  rw [Node.branch .BEQ 10 0 16 true (rv_next% rangePC [25]) (by rw [caller.ok]; rfl),
      load .ld 11 8 8 ((innerSP d)+8) (rv_next% rangePC [26]) (stackWord _ fields.table)
        (by rw [effective,caller.fmt]; rfl),
      load .ld 10 8 0 (innerSP d) (rv_next% rangePC [27]) (stackWord _ fields.receiver)
        (by change u.get 8 + 0#64 = _; rw [caller.fmt,BitVec.add_zero]),
      load .ld 13 11 24 (vtable+24) (rv_next% rangePC [28]) (data.writer.word ro)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem afterDots_caller {d : LogSite} (caller : RangeCaller u d) (w : PAddr) :
    RangeCaller (afterDots u w) d := ⟨rfl,caller.sp,caller.fmt,caller.arg⟩

end M0.Runtime.Format.Console
