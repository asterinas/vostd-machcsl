import M0.Runtime.FrameAllocator.Feed.Head
import M0.Runtime.Metadata.Borrow.Proof
import Batteries.Tactic.OpenPrivate

/-! Fill the eight doublewords of the log record and link the decoded
AUIPC/JALR pair. Its return address is the start of the reloading code. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Take (stack)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

namespace Log

open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

def bodyOps : List Instruction :=
  let p := body
  [⟨p,p+4,.core (.simple (.addi 10 11 0x3d6))⟩,
   ⟨p+4,p+6,.core (.simple (.addi 11 0 1))⟩,
   ⟨p+6,p+8,.store .sd 2 11 0x180⟩,
   ⟨p+8,p+10,.store .sd 2 0 0x188⟩,
   ⟨p+10,p+12,.store .sd 2 10 0x190⟩,
   ⟨p+12,p+14,.core (.simple (.addi 10 2 0x1c8))⟩,
   ⟨p+14,p+16,.store .sd 2 10 0x198⟩,
   ⟨p+16,p+20,.core (.simple (.auipc 10 0x16))⟩,
   ⟨p+20,p+24,.core (.simple (.auipc 11 0x16))⟩,
   ⟨p+24,p+28,.core (.simple (.addi 10 10 0x48))⟩,
   ⟨p+28,p+32,.core (.simple (.addi 11 11 0x5e))⟩,
   ⟨p+32,p+34,.store .sd 2 10 0x1a0⟩,
   ⟨p+34,p+36,.core (.simple (.addi 10 0 0x1a))⟩,
   ⟨p+36,p+38,.store .sd 2 10 0x1a8⟩,
   ⟨p+38,p+40,.store .sd 2 11 0x1b0⟩,
   ⟨p+40,p+44,.core (.simple (.addi 10 0 0x3d))⟩,
   ⟨p+44,p+46,.store .sd 2 10 0x1b8⟩,
   ⟨p+46,p+48,.core (.simple (.addi 10 2 0x180))⟩,
   ⟨p+48,p+52,.core (.simple (.auipc 1 0xffff5))⟩,
   ⟨p+52,Feed.entry,.core (.jalr 1 1 0x782)⟩]

theorem bodyDecoded : data.map Site.instruction = bodyOps := by kernel_rfl

def payload : Stores :=
  [(stack+0x180,1),(stack+0x188,0),(stack+0x190,0xffffffff80280070),
   (stack+0x198,stack+0x1c8),(stack+0x1a0,0xffffffff8027fd0c),(stack+0x1a8,0x1a),
   (stack+0x1b0,0xffffffff8027fd26),(stack+0x1b8,0x3d)]

def result (r : RegMap) : RegMap :=
  let q := ((r.set 10 0xffffffff80280070).set 11 1).set 10 (stack+0x1c8)
  let a := (q.set 10 (body+16+0x16000)).set 11 (body+20+0x16000)
  let b := (a.set 10 0xffffffff8027fd0c).set 11 0xffffffff8027fd26
  let c := ((b.set 10 0x1a).set 10 0x3d).set 10 (stack+0x180)
  (c.set 1 (body+48+BitVec.signExtend 64 (0xffff5#20 ++ 0#12))).set 1 Feed.entry

variable {m : Memory} {r : RegMap}

theorem bodyRun (space : Walk.StackSpace m) (sp : r.get 2 = stack)
    (base : r.get 11 = make+4+0x16000) :
    Early.run body ⟨r,m⟩ data imageBank = some (exitPC,⟨result r,install m payload⟩) := by
  have slots := StackStores.ready payload space
  unfold payload at slots
  have fmt : r.get 11 + BitVec.signExtend 64 (0x3d6#12) = 0xffffffff80280070 := by
    rw [base]
    decide +kernel
  apply Instruction.link bodyDecoded
  unfold bodyOps
  erw [Steps.addi _ fmt,PadIntegral.literal 1,
    Segment.save slots (congrArg (·+0x180) sp),
    Segment.save slots.tail (congrArg (·+0x188) sp),
    Segment.save slots.tail.tail (congrArg (·+0x190) sp),
    Steps.addi (stack+0x1c8) (congrArg (·+0x1c8) sp),
    Segment.save slots.tail.tail.tail (congrArg (·+0x198) sp),
    PadIntegral.core 10 (body+16+0x16000),PadIntegral.core 11 (body+20+0x16000),
    Steps.addi 0xffffffff8027fd0c
      (by change body+16+0x16000+BitVec.signExtend 64 (0x48#12) = _; decide +kernel),
    Steps.addi 0xffffffff8027fd26
      (by change body+20+0x16000+BitVec.signExtend 64 (0x5e#12) = _; decide +kernel),
    Segment.save slots.tail.tail.tail.tail (congrArg (·+0x1a0) sp),
    PadIntegral.literal 0x1a,
    Segment.save slots.tail.tail.tail.tail.tail (congrArg (·+0x1a8) sp),
    Segment.save slots.tail.tail.tail.tail.tail.tail (congrArg (·+0x1b0) sp),
    PadIntegral.literal 0x3d,
    Segment.save slots.tail.tail.tail.tail.tail.tail.tail (congrArg (·+0x1b8) sp),
    Steps.addi (stack+0x180) (congrArg (·+0x180) sp),
    M0.Runtime.Metadata.Borrow.call exitPC]
  rfl

theorem stores (s : State) (lo hi : PAddr) (saved : Spilled s m lo hi)
    (space : Walk.StackSpace m) (head : Header m (header m)) :
    let t := install (header m) payload
    Saved t stack s.regs ∧ Record t stack lo hi ∧ Writes m t (physical (stack+0x180)) 88 := by
  have slots := StackStores.ready payload (m := header m) (fun h => head.writes.has (space h))
  have sep : (payload.map Prod.fst).Pairwise Borrow.disjoint := by decide +kernel
  have w := StackStores.footprint (header m) payload (physical (stack+0x180)) 64
  have edits : Writes m (install (header m) payload) (physical (stack+0x180)) 88 :=
    (head.writes.widen (by decide +kernel) (by decide +kernel)).trans
      (w.widen (by decide +kernel) (by decide +kernel))
  refine ⟨⟨edits.keep saved.saved.resume ?_,edits.keep saved.saved.left ?_,
    edits.keep saved.saved.right ?_,edits.keep saved.saved.count ?_,edits.keep saved.saved.index ?_⟩,
    ⟨⟨edits.keep saved.range.lo ?_,edits.keep saved.range.hi ?_⟩,
      (StackStores.read slots sep 0 _ _).2,(StackStores.read slots sep 1 _ _).2,
      (StackStores.read slots sep 2 _ _).2,(StackStores.read slots sep 3 _ _).2,
      (StackStores.read slots sep 4 _ _).2,(StackStores.read slots sep 5 _ _).2,
      (StackStores.read slots sep 6 _ _).2,(StackStores.read slots sep 7 _ _).2,
      w.keep head.line ?_,w.keep head.level ?_,w.keep head.value ?_,w.keep head.display ?_⟩,edits⟩
  all_goals decide +kernel

end Log
end M0.Runtime.FrameAllocator.Feed
