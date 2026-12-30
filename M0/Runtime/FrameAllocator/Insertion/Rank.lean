import M0.Runtime.FrameAllocator.Insertion.ProbeCode
import M0.Runtime.Metadata.Steps

/-! Rank selection before a buddy lookup. The local compiler path
omits the redundant unsigned upper test. Each branch displacement is
checked at the corresponding global or local call site. -/
namespace M0.Runtime.FrameAllocator.Insertion.Rank
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (branch literal)

set_option maxRecDepth 65536
set_option maxHeartbeats 1550000

structure Code where
  start : PAddr
  rankPC : PAddr
  selectPC : PAddr
  locate : PAddr
  exitPC : PAddr
  top : Nat
  guard : Bool
  test : List Site
  rank : List Site
  selectPool : List Site

def off (pc dest : PAddr) : BitVec 13 := (dest-pc).truncate 13

def last (c : Code) := c.rankPC + (if c.guard then 6 else 2)

def testOps (c : Code) : List Instruction :=
  [⟨c.start,c.locate,.core (.simple (.branch .BNE 18 0 (off c.start c.rankPC)))⟩]

def rankOps (c : Code) : List Instruction :=
  [⟨c.rankPC,c.rankPC+2,.core (.simple (.addi 10 0 (BitVec.ofNat 12 c.top)))⟩] ++
    (if c.guard then
      [⟨c.rankPC+2,last c,.core (.simple (.branch .BLTU 10 18 (off (c.rankPC+2) c.exitPC)))⟩]
      else []) ++
    [⟨last c,c.selectPC,.core (.simple (.branch .BEQ 18 10 (off (last c) c.exitPC)))⟩]

def back (c : Code) : BitVec 21 := (c.locate - (c.selectPC+8)).truncate 21

def selectOps (c : Code) : List Instruction :=
  [⟨c.selectPC,c.selectPC+4,.core (.simple (.slli 24 18 5))⟩,
   ⟨c.selectPC+4,c.selectPC+8,.core (.simple (.add 8 27 24))⟩,
   ⟨c.selectPC+8,c.selectPC+10,.jump 0 (back c)⟩]

structure Linked (c : Code) : Prop where
  positive : 0 < c.top
  bound : c.top < 32
  test : c.test.map Site.instruction = testOps c
  rank : c.rank.map Site.instruction = rankOps c
  select : c.selectPool.map Site.instruction = selectOps c
  lit : (BitVec.ofNat 12 c.top).signExtend 64 = BitVec.ofNat 64 c.top
  rankPC : c.rankPC.toNat % 2 = 0
  exit : c.exitPC.toNat % 2 = 0
  locate : c.locate.toNat % 2 = 0
  nonzero : c.start + (off c.start c.rankPC).signExtend 64 = c.rankPC
  guard : c.rankPC+2 + (off (c.rankPC+2) c.exitPC).signExtend 64 = c.exitPC
  maximal : last c + (off (last c) c.exitPC).signExtend 64 = c.exitPC
  jump : c.selectPC+8+(back c).signExtend 64 = c.locate

structure Inputs (s : State) (base : PAddr) (k top : Nat) : Prop where
  order : s.regs.get 18 = BitVec.ofNat 64 k
  pool : s.regs.get 8 = base
  set : s.regs.get 27 = base
  small : k < top+1

def selected (c : Code) (s : State) (base : PAddr) (k : Nat) :=
  ((s.set 10 (BitVec.ofNat 64 c.top)).set 24 (BitVec.ofNat 64 k <<< 5)).set 8 (bucketVA base k)

def sites (c : Code) (k : Nat) := if k = 0 then c.test else c.test ++ c.rank ++ c.selectPool

variable {s : State} {base : PAddr} {k : Nat} {c : Code}

theorem testRun (d : Linked c) (h : Inputs s base k c.top) :
    Early.run c.start s c.test imageBank = some (if k ≠ 0 then c.rankPC else c.locate,s) := by
  have cond : bcond .BNE (s.regs.get 18) 0 = decide (k ≠ 0) := by
    rw [h.order]
    exact (by decide +kernel : ∀ i : Fin 32, bcond .BNE (BitVec.ofNat 64 i.val) 0 =
      decide (i.val ≠ 0)) ⟨_,Nat.lt_of_lt_of_le h.small d.bound⟩
  apply Instruction.link d.test
  unfold testOps
  erw [branch _ d.rankPC (by exact cond) d.nonzero]
  simp only [decide_eq_true_eq]
  rfl

theorem rankRun (d : Linked c) (h : Inputs s base k c.top) :
    Early.run c.rankPC s c.rank imageBank =
      some (if k = c.top then c.exitPC else c.selectPC,s.set 10 (BitVec.ofNat 64 c.top)) := by
  have bound := d.bound
  have small := h.small
  have cond : bcond .BEQ (s.regs.get 18) (BitVec.ofNat 64 c.top) = decide (k = c.top) := by
    rw [h.order]
    apply Bool.eq_iff_iff.mpr
    simp only [bcond,beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun eq => by have same := congrArg BitVec.toNat eq; simp at same; omega,
      fun eq => by rw [eq]⟩
  have safe : bcond .BLTU (BitVec.ofNat 64 c.top) (s.regs.get 18) = false := by
    rw [h.order]
    simp [bcond,BitVec.ult_eq_decide]
    omega
  apply Instruction.link d.rank
  unfold rankOps
  cases guard : c.guard
  · have skip : c.rankPC+2 = last c := by simp [last,guard]
    simp only [Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
    erw [literal _ d.lit,skip,branch _ d.exit (by exact cond) d.maximal]
    simp only [decide_eq_true_eq]
    rfl
  simp only [ite_true,List.cons_append,List.nil_append]
  erw [literal _ d.lit,branch false d.exit (by exact safe) d.guard,
    branch _ d.exit (by exact cond) d.maximal]
  simp only [decide_eq_true_eq]
  rfl

theorem maxRun (d : Linked c) (h : Inputs s base c.top c.top) :
    Early.run c.start s (c.test ++ c.rank) imageBank = some (c.exitPC,s.set 10 (BitVec.ofNat 64 c.top)) := by
  have test := testRun d h
  have rank := rankRun d h
  rw [ite_eq_left (Nat.ne_of_gt d.positive)] at test
  rw [ite_eq_left rfl] at rank
  exact Early.run_chain test rank

theorem selectRun (d : Linked c) (h : Inputs s base k c.top) :
    Early.run c.selectPC (s.set 10 (BitVec.ofNat 64 c.top)) c.selectPool imageBank =
      some (c.locate,selected c s base k) := by
  have scaled : s.regs.get 18 <<< 5 = BitVec.ofNat 64 k <<< 5 := by rw [h.order]
  have pool : s.regs.get 27 + (BitVec.ofNat 64 k <<< 5) = bucketVA base k := by rw [h.set]; rfl
  apply Instruction.link d.select
  unfold selectOps State.set
  erw [Segment.shl (BitVec.ofNat 64 k <<< 5) (by exact scaled),
    Segment.add (bucketVA base k) (by exact pool),Steps.jump c.locate d.jump d.locate]
  rfl

theorem choose (d : Linked c) (h : Inputs s base k c.top) (small : k ≠ c.top) :
    ∃ t, Early.run c.start s (sites c k) imageBank = some (c.locate,t) ∧
      t.mem = s.mem ∧ Probe.Keeps s t ∧ t.regs.get 8 = bucketVA base k := by
  have go := testRun d h
  by_cases zero : k = 0
  · subst k
    have list : s.regs.get 8 = bucketVA base 0 := by rw [h.pool]; exact (BitVec.add_zero _).symm
    exact ⟨s,go,rfl,fun _ _ => rfl,list⟩
  have pass := rankRun d h
  rw [ite_eq_left zero] at go
  rw [ite_eq_right small] at pass
  rw [sites,ite_eq_right zero]
  refine ⟨_,Early.run_chain (Early.run_chain go pass) (selectRun d h),rfl,?_,rfl⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.FrameAllocator.Insertion.Rank
