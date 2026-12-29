import M0.Runtime.FrameAllocator.Feed.Spec
import M0.Runtime.Metadata.StackStores

/-! The seven SD instructions save the iterator's five live values and
the two bounds. The actual level 8 takes the logging path (threshold 6).
The noncontiguous write ranges are kept separate for the next iteration. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Take (stack)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

namespace Log

def fields : Saves := [(15,8),(20,0xc0),(21,0xc8),(30,0xd0),(19,0x138),(11,0x170),(16,0x178)]

def spills (r : RegMap) (lo hi : PAddr) : Stores :=
  [(stack+8,r.get 15),(stack+0xc0,r.get 20),(stack+0xc8,r.get 21),
   (stack+0xd0,r.get 30),(stack+0x138,r.get 19),(stack+0x170,lo),(stack+0x178,hi)]

theorem saveDecoded : save.map Site.instruction = storeOps entry fields := by kernel_rfl

def testOps : List Instruction :=
  [⟨level,level+4,.core (.simple (.auipc 10 0x22))⟩,
   ⟨level+4,level+8,.load .lb 10 10 0x548⟩,
   ⟨level+8,level+10,.core (.simple (.addi 12 0 6))⟩,
   ⟨level+10,make,.core (.simple (.branch .BGEU 1 10 0x5e))⟩]

theorem testDecoded : test.map Site.instruction = testOps := by kernel_rfl

structure Spilled (s : State) (m : Memory) (lo hi : PAddr) : Prop where
  saved : Saved m stack s.regs
  range : Range m stack lo hi
  shape : Shape s.mem m
  keep : ∀ {a k v}, Word s.mem a k v → apart (physical (stack+8)) 8 a k →
    apart (physical (stack+0xc0)) 24 a k → apart (physical (stack+0x138)) 8 a k →
    apart (physical (stack+0x170)) 104 a k → Word m a k v

variable {s : State} {lo hi : PAddr} {m : Memory}

private theorem below {a x y : PAddr} {k n : Nat} (hi : apart y n a k)
    (small : y.toNat ≤ x.toNat ∧ x.toNat+8 ≤ y.toNat+n := by decide +kernel) :
    apart x 8 a k := by unfold apart at *; omega

theorem saveRun (h : Ready s lo hi) :
    ∃ m, Early.run entry s save imageBank = some (level,⟨s.regs,m⟩) ∧ Spilled s m lo hi := by
  have ready := StackStores.ready (spills s.regs lo hi) h.space
  have disjoint : ((spills s.regs lo hi).map Prod.fst).Pairwise Borrow.disjoint := by
    simp only [spills,List.map_cons,List.map_nil]
    decide +kernel
  have args : assignments s.regs fields = spills s.regs lo hi := by
    simp only [spills,assignments,fields,List.map_cons,List.map_nil,h.sp,h.lo,h.hi]
    rfl
  refine ⟨_,?_,⟨(StackStores.read ready disjoint 0 _ _).2,(StackStores.read ready disjoint 1 _ _).2,
    (StackStores.read ready disjoint 2 _ _).2,(StackStores.read ready disjoint 3 _ _).2,
    (StackStores.read ready disjoint 4 _ _).2⟩,
    ⟨(StackStores.read ready disjoint 5 _ _).2,(StackStores.read ready disjoint 6 _ _).2⟩,
    installed _ _,?_⟩
  · apply Instruction.link saveDecoded
    rw [← args] at ready ⊢
    rw [← List.append_nil (storeOps entry fields),push ready]
    rfl
  intro a k v old p q r w
  apply preserve _ old
  intro item hit
  simp only [spills,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact p
  · exact below q
  · exact below q
  · exact below q
  · exact r
  · exact below w
  exact below w

def checked (r : RegMap) := ((r.set 10 (level+0x22000)).set 10 8).set 12 6

theorem testRun (h : Ready s lo hi) (saved : Spilled s m lo hi) :
    Early.run level ⟨s.regs,m⟩ test imageBank = some (make,⟨checked s.regs,m⟩) := by
  have word : Read imageBank m KA.logLevel 1 8 :=
    ⟨by decide +kernel,saved.keep h.level (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩
  apply Instruction.link testDecoded
  unfold testOps
  erw [PadIntegral.core 10 (level+0x22000),PadIntegral.load (op := .lb) word
      (by change level+0x22000+BitVec.signExtend 64 (0x548#12) = _; decide +kernel),
    PadIntegral.literal 6,
    PadIntegral.branch (dest := dispatch) false (by decide +kernel)
      (by change bcond .BGEU (s.regs.get 1) 8 = false; rw [h.ra]; rfl)
      (by decide +kernel)]
  rfl

end Log
end M0.Runtime.FrameAllocator.Feed
