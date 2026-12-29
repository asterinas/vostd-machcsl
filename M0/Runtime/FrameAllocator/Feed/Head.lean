import M0.Code.Advance
import M0.Code.Project
import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.Feed.Save
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.Metadata.Steps

/-! Build a single formatting argument referring back to the pair of
bounds. The source line (SW) is immediately followed by the level (SB).
Neither write relies on the old contents of the slot. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Take (stack)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

namespace Log

def headOps : List Instruction := rv_ops% head

theorem headDecoded : head.map Site.instruction = headOps := by kernel_rfl

def args : Stores := [(stack+Log.argOffset,stack+0x170),(stack+0x1d0,KA.fmtRange)]

def header (m : Memory) :=
  put (physical (stack+0x1c4)) 1 6 (put (physical (stack+0x1c0)) 4 sourceLine (install m args))

def prepared (r : RegMap) :=
  let x := (r.set 10 (PcRel.upper make KA.fmtRange)).set 11 (PcRel.upper (rv_next% make [1]) formatPtr)
  ((x.set 10 KA.fmtRange).set 13 (stack+0x170)).set 10 sourceLine

structure Header (m t : Memory) : Prop where
  line : Word t (physical (stack+0x1c0)) 4 sourceLine
  level : Word t (physical (stack+0x1c4)) 1 6
  value : Word t (physical (stack+Log.argOffset)) 8 (stack+0x170)
  display : Word t (physical (stack+0x1d0)) 8 KA.fmtRange
  writes : Writes m t (physical (stack+0x1c0)) 24

variable {m : Memory} {r : RegMap}

theorem headRun (space : Walk.StackSpace m) (sp : r.get 2 = stack) (six : r.get 12 = 6) :
    Early.run make ⟨r,m⟩ head imageBank = some (body,⟨prepared r,header m⟩) ∧
      Header m (header m) := by
  have slots := StackStores.ready args space
  have sep : (args.map Prod.fst).Pairwise Borrow.disjoint := by decide +kernel
  have argsEdit := StackStores.footprint m args (physical (stack+0x1c0)) 24
  have line : Has (install m args) (physical (stack+0x1c0)) 4 :=
    argsEdit.has (Segment.narrow (space (by decide +kernel)) (by decide))
  have lvl : Has (install m args) (physical (stack+0x1c4)) 1 :=
    argsEdit.has (Segment.narrow (space (by decide +kernel)) (by decide))
  have flag := lvl.put (physical (stack+0x1c0)) 4 sourceLine
  constructor
  · apply Instruction.link headDecoded
    unfold args at slots
    unfold headOps
    erw [PadIntegral.core 10 (PcRel.upper make KA.fmtRange),PadIntegral.core 11 (PcRel.upper (rv_next% make [1]) formatPtr),
      Steps.addi KA.fmtRange
      (by change PcRel.upper make KA.fmtRange +
        BitVec.signExtend 64 (PcRel.lo12 make KA.fmtRange) = _; decide +kernel),
      Steps.addi (stack+0x170) (congrArg (· + 0x170) sp),
      Segment.save slots (congrArg (· + Log.argOffset) sp),
      Segment.save slots.tail (congrArg (· + 0x1d0) sp),
      PadIntegral.literal sourceLine,
      Segment.store (op := .sw) (by decide +kernel) line sourceLine (congrArg (· + 0x1c0) sp),
      Segment.store (op := .sb) (by decide +kernel) flag 6 (congrArg (· + 0x1c4) sp)
        (by change Store.sb.value (r.get 12) = _; rw [six]; rfl)]
    rfl
  refine ⟨other (same line _) (by decide +kernel) _,same flag _,?_,?_,?_⟩
  · exact other (other (StackStores.read slots sep 0 _ _).2 (by decide +kernel) _)
      (by decide +kernel) _
  · exact other (other (StackStores.read slots sep 1 _ _).2 (by decide +kernel) _)
      (by decide +kernel) _
  refine (argsEdit.trans ((Writes.store _ _ _ _).widen ?_ ?_)).trans
    ((Writes.store _ _ _ _).widen ?_ ?_)
  all_goals decide +kernel

end Log
end M0.Runtime.FrameAllocator.Feed
