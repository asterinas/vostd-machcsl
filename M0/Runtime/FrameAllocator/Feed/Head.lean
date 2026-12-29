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

def headOps : List Instruction :=
  let p := make
  [⟨p,p+4,.core (.simple (.auipc 10 0xffffd))⟩,
   ⟨p+4,p+8,.core (.simple (.auipc 11 0x16))⟩,
   ⟨p+8,p+12,.core (.simple (.addi 10 10 0xd02))⟩,
   ⟨p+12,p+14,.core (.simple (.addi 13 2 0x170))⟩,
   ⟨p+14,p+16,.store .sd 2 13 0x1c8⟩,
   ⟨p+16,p+18,.store .sd 2 10 0x1d0⟩,
   ⟨p+18,p+22,.core (.simple (.addi 10 0 0xe4))⟩,
   ⟨p+22,p+26,.store .sw 2 10 0x1c0⟩,
   ⟨p+26,body,.store .sb 2 12 0x1c4⟩]

theorem headDecoded : head.map Site.instruction = headOps := by kernel_rfl

def args : Stores := [(stack+0x1c8,stack+0x170),(stack+0x1d0,0xffffffff80266998)]

def header (m : Memory) :=
  put (physical (stack+0x1c4)) 1 6 (put (physical (stack+0x1c0)) 4 0xe4 (install m args))

def prepared (r : RegMap) :=
  let x := (r.set 10 (make+(-0x3000))).set 11 (make+4+0x16000)
  ((x.set 10 0xffffffff80266998).set 13 (stack+0x170)).set 10 0xe4

structure Header (m t : Memory) : Prop where
  line : Word t (physical (stack+0x1c0)) 4 0xe4
  level : Word t (physical (stack+0x1c4)) 1 6
  value : Word t (physical (stack+0x1c8)) 8 (stack+0x170)
  display : Word t (physical (stack+0x1d0)) 8 0xffffffff80266998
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
  have flag := lvl.put (physical (stack+0x1c0)) 4 0xe4
  constructor
  · apply Instruction.link headDecoded
    unfold args at slots
    unfold headOps
    erw [PadIntegral.core 10 (make+(-0x3000)),PadIntegral.core 11 (make+4+0x16000),
      Steps.addi 0xffffffff80266998
        (by change make+(-0x3000)+BitVec.signExtend 64 (0xd02#12) = _; decide +kernel),
      Steps.addi (stack+0x170) (congrArg (· + 0x170) sp),
      Segment.save slots (congrArg (· + 0x1c8) sp),
      Segment.save slots.tail (congrArg (· + 0x1d0) sp),
      PadIntegral.literal 0xe4,
      Segment.store (op := .sw) (by decide +kernel) line 0xe4 (congrArg (· + 0x1c0) sp),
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
