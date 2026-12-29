import M0.Code.Advance
import M0.Code.Project
import M0.Layout.PcRel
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

def bodyOps : List Instruction := rv_ops% data

theorem bodyDecoded : data.map Site.instruction = bodyOps := by kernel_rfl

def payload : Stores :=
  [(stack+0x180,1),(stack+0x188,0),(stack+0x190,Log.formatPtr),
   (stack+0x198,stack+Log.argOffset),(stack+0x1a0,Log.moduleAddr),(stack+0x1a8,0x1a),
   (stack+0x1b0,Log.fileAddr),(stack+0x1b8,0x3d)]

def result (r : RegMap) : RegMap :=
  let q := ((r.set 10 Log.formatPtr).set 11 1).set 10 (stack+Log.argOffset)
  let a := (q.set 10 (PcRel.upper (rv_next% body [7]) moduleAddr)).set 11 (PcRel.upper (rv_next% body [8]) fileAddr)
  let b := (a.set 10 Log.moduleAddr).set 11 Log.fileAddr
  let c := ((b.set 10 0x1a).set 10 0x3d).set 10 (stack+0x180)
  (c.set 1 (PcRel.upper (rv_next% body [18]) KA.writeLog)).set 1 Feed.entry

variable {m : Memory} {r : RegMap}

theorem bodyRun (space : Walk.StackSpace m) (sp : r.get 2 = stack)
    (base : r.get 11 = PcRel.upper (rv_next% make [1]) formatPtr) :
    Early.run body ⟨r,m⟩ data imageBank = some (exitPC,⟨result r,install m payload⟩) := by
  have slots := StackStores.ready payload space
  unfold payload at slots
  have fmt : r.get 11 + BitVec.signExtend 64 (PcRel.lo12 (rv_next% make [1]) formatPtr) = Log.formatPtr := by
    rw [base]
    decide +kernel
  apply Instruction.link bodyDecoded
  unfold bodyOps
  erw [Steps.addi _ fmt,PadIntegral.literal 1,
    Segment.save slots (congrArg (·+0x180) sp),
    Segment.save slots.tail (congrArg (·+0x188) sp),
    Segment.save slots.tail.tail (congrArg (·+0x190) sp),
    Steps.addi (stack+Log.argOffset) (congrArg (·+Log.argOffset) sp),
    Segment.save slots.tail.tail.tail (congrArg (·+0x198) sp),
    PadIntegral.core 10 (PcRel.upper (rv_next% body [7]) moduleAddr),PadIntegral.core 11 (PcRel.upper (rv_next% body [8]) fileAddr),
    Steps.addi Log.moduleAddr
      (by change PcRel.upper (rv_next% body [7]) moduleAddr +
        BitVec.signExtend 64 (PcRel.lo12 (rv_next% body [7]) moduleAddr) = _; decide +kernel),
    Steps.addi Log.fileAddr
      (by change PcRel.upper (rv_next% body [8]) fileAddr +
        BitVec.signExtend 64 (PcRel.lo12 (rv_next% body [8]) fileAddr) = _; decide +kernel),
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
