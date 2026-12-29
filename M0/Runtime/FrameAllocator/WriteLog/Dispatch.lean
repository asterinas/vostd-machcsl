import M0.Runtime.FrameAllocator.WriteLog.Spec
import M0.Runtime.Metadata.StackStores
import M0.Runtime.Metadata.Steps

/-! The dispatch byte is still zero. The logger saves s0/s1 and its
return address before selecting the built-in serial path. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open FrameMeta (csrPC setupPC shiftPC formatPC)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def dispatchOps : List Instruction :=
  let p := KA.writeLog
  [⟨p,p+2,.core (.simple (.addi 2 2 0xf90))⟩,
   ⟨p+2,p+4,.store .sd 2 1 0x68⟩,
   ⟨p+4,p+6,.store .sd 2 8 0x60⟩,
   ⟨p+6,p+8,.store .sd 2 9 0x58⟩,
   ⟨p+8,p+10,.core (.simple (.add 11 0 10))⟩,
   ⟨p+10,p+14,.core (.simple (.auipc 12 0x2d))⟩,
   ⟨p+14,p+18,.core (.simple (.addi 12 12 0xd60))⟩,
   ⟨p+18,p+22,.load .lb 13 12 0x18⟩,
   ⟨p+22,p+24,.core (.simple (.addi 10 0 2))⟩,
   ⟨p+24,p+28,.core (.fence 0 2 3 0 0)⟩,
   ⟨p+28,p+32,.core (.simple (.branch .BNE 13 10 0x16))⟩]

theorem dispatchDecoded : FrameMeta.Sites.dispatch.map Site.instruction = dispatchOps := by kernel_rfl

def spills (r : RegMap) : Stores :=
  [(stack+104,r.get 1),(stack+96,r.get 8),(stack+88,r.get 9)]

def setup (r : RegMap) :=
  let q := ((r.set 2 stack).set 11 record).set 12 (KA.writeLog+10+0x2d000)
  ((q.set 12 KA.logLevel).set 13 0).set 10 2

structure Dispatched (s : State) (m : Memory) : Prop where
  saved : Saved m s.regs
  writes : Writes s.mem m (physical (stack+88)) 24

variable {s : State} {m : Memory} {lo hi : PAddr}

theorem dispatch (h : Ready s lo hi) : ∃ m,
    Early.run KA.writeLog s FrameMeta.Sites.dispatch imageBank = some (fallbackPC,⟨setup s.regs,m⟩) ∧
    Dispatched s m := by
  let xs := spills s.regs
  have slots := StackStores.ready (spills s.regs) h.space
  have disjoint : (xs.map Prod.fst).Pairwise Borrow.disjoint := by
    simp only [xs,spills,List.map_cons,List.map_nil]
    decide +kernel
  have saved := StackStores.footprint s.mem (spills s.regs) (physical (stack+88)) 24
  have custom : Read imageBank (install s.mem xs) (KA.logLevel+24) 1 0 :=
    ⟨by decide +kernel,saved.keep h.custom (by decide +kernel)⟩
  refine ⟨_,?_,⟨(StackStores.read slots disjoint 0 _ _).2,(StackStores.read slots disjoint 1 _ _).2,
    (StackStores.read slots disjoint 2 _ _).2⟩,saved⟩
  apply Instruction.link dispatchDecoded
  unfold dispatchOps
  unfold spills at slots
  erw [PadIntegral.adjust stack (by rw [h.sp]; decide +kernel),
    Segment.save slots,Segment.save slots.tail,Segment.save slots.tail.tail,
    PadIntegral.move record (by exact h.ptr),
    PadIntegral.core 12 (KA.writeLog+10+0x2d000),
    Steps.addi KA.logLevel
      (by change KA.writeLog+10+0x2d000+BitVec.signExtend 64 (0xd60#12) = _; decide +kernel),
    PadIntegral.load (op := .lb) custom,PadIntegral.literal 2]
  rw [execute,ite_eq_left rfl]
  rfl

end M0.Runtime.FrameAllocator.WriteLog
