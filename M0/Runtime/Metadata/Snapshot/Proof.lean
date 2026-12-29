import M0.Code.Advance
import M0.Runtime.Metadata.Snapshot.Spec
import M0.Runtime.Metadata.Snapshot.Lock
import M0.Runtime.Metadata.StackStores
import M0.Runtime.Metadata.Borrow.Commit.Release
import M0.Runtime.Metadata.Borrow.Captured.Pool

/-! The allocator lock is acquired and released exactly once on this
path. Its byte release preserves all four bytes of the lock word and
both pairs of cursor bounds spilled just before the fence. -/
namespace M0.Runtime.Metadata.Snapshot
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (Read load core literal branch)
open Report (alloc)
open Captured.Pool (moveFields)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def testOps := testOpsAt entry

def readOps : List Instruction :=
  let p := loaded
  [⟨p,p+2,.load .ld 11 10 0x8⟩,
   ⟨p+2,p+6,.core (.simple (.branch .BEQ 11 0 0x4fc))⟩,
   ⟨p+6,p+8,.core (.simple (.addi 24 0 0x0))⟩,
   ⟨p+8,p+10,.core (.simple (.addi 11 0 0x0))⟩,
   ⟨p+10,p+12,.load .ld 12 10 0x10⟩,
   ⟨p+12,p+14,.load .ld 13 10 0x20⟩,
   ⟨p+14,p+16,.load .ld 14 10 0x30⟩,
   ⟨p+16,p+18,.load .ld 15 10 0x38⟩,
   ⟨p+18,p+20,.store .sd 2 12 0x38⟩,
   ⟨p+20,p+22,.store .sd 2 14 0x40⟩,
   ⟨p+22,p+24,.store .sd 2 13 0x48⟩,
   ⟨p+24,p+26,.store .sd 2 15 0x50⟩]

theorem decoded : sites.map Site.instruction =
    testOps ++ (readOps ++ Commit.releaseOps releasePC 10) := by kernel_rfl

def spillsAt (p : PAddr) (a : Pools.Arena) (low high : PAddr) : Stores :=
  [(p,a.lowBase),(p+8,low),(p+16,a.highBase),(p+24,high)]

abbrev spills := spillsAt (metaSP+56)

theorem saveAt {m : Memory} {p : PAddr} {a : Pools.Arena} {low high : PAddr}
    (slots : CanStore m (spillsAt p a low high))
    (sep : [p,p+8,p+16,p+24].Pairwise Borrow.disjoint := by decide +kernel) :
    SavedAt p (install m (spillsAt p a low high)) a low high :=
  ⟨StackStores.read slots sep 0 _ _,StackStores.read slots sep 1 _ _,
   StackStores.read slots sep 2 _ _,StackStores.read slots sep 3 _ _⟩

def result (s : State) (a : Pools.Arena) (low high : PAddr) : State :=
  let r := (((acquired s).regs.set 11 1).set 24 0).set 11 0
  ⟨(((r.set 12 a.lowBase).set 13 a.highBase).set 14 low).set 15 high,
    put alloc 1 0 (install (acquired s).mem (spills a low high))⟩

variable {s : State} {a : Pools.Arena} {low high : PAddr}

theorem takeLock (h : Ready s a low high) :
    lock.run s = some ((rv_next% entry [1]),acquired s) :=
  takeLockAt entry amo h.allocator h.one h.fields.flag

private theorem slots (h : Ready s a low high) :
    CanStore (acquired s).mem (spills a low high) :=
  StackStores.ready _ (fun hit => (h.space hit).put _ _ _)

theorem filled (h : Ready s a low high) :
    Fields a (install (acquired s).mem (spills a low high)) low 1 high metaFrame :=
  moveFields h.fields.acquire (StackStores.footprint (acquired s).mem (spills a low high)
    (physical (metaSP+56)) 32)

private theorem executeAll (h : Ready s a low high) :
    Instruction.execute imageBank loaded (acquired s)
      (readOps ++ Commit.releaseOps releasePC 10) =
      some (exitPC,result s a low high) := by
  have f := h.fields.acquire
  have active : Read imageBank (acquired s).mem (KA.allocator+8) 8 1 :=
    ⟨by decide +kernel,f.active⟩
  have base : Read imageBank (acquired s).mem (KA.allocator+16) 8 a.lowBase :=
    ⟨by decide +kernel,f.base⟩
  have second : Read imageBank (acquired s).mem (KA.allocator+32) 8 a.highBase :=
    ⟨by decide +kernel,f.second⟩
  have cursor : Read imageBank (acquired s).mem (KA.allocator+48) 8 low :=
    ⟨by decide +kernel,f.cursor⟩
  have last : Read imageBank (acquired s).mem (KA.allocator+56) 8 high :=
    ⟨by decide +kernel,f.last⟩
  have space := slots h
  have wrote := filled h
  unfold spills spillsAt at space
  simp only [readOps,List.cons_append,List.nil_append]
  erw [load (op := .ld) (x := 1) active (congrArg (·+8) h.allocator),
    branch (dest := (rv_next% loaded [1])+0x4fc) false (by decide +kernel) (by rfl) (by rfl),
    literal 0,literal 0,load (op := .ld) (x := a.lowBase) base (congrArg (·+16) h.allocator),
    load (op := .ld) (x := a.highBase) second (congrArg (·+32) h.allocator),
    load (op := .ld) (x := low) cursor (congrArg (·+48) h.allocator),
    load (op := .ld) (x := high) last (congrArg (·+56) h.allocator),
    Segment.save space (congrArg (·+56) h.sp),
    Segment.save space.tail (congrArg (·+64) h.sp),
    Segment.save space.tail.tail (congrArg (·+72) h.sp),
    Segment.save space.tail.tail.tail (congrArg (·+80) h.sp)]
  have step := Commit.unlock releasePC (r := (result s a low high).regs)
    (baseReg := 10) (by exact h.allocator) (release wrote.whole wrote.flag).1 []
  rw [List.append_nil] at step
  exact step.trans rfl

theorem execute (h : Ready s a low high) :
    Early.run (rv_next% entry [1]) (acquired s) sites imageBank =
      some (exitPC,result s a low high) :=
  Instruction.link decoded ((checkAt entry s _).trans (executeAll h))

theorem postOf (h : Ready s a low high) : Post s (result s a low high) a low high := by
  have start := Writes.store s.mem alloc 4 1
  have copied := StackStores.footprint (acquired s).mem (spills a low high)
    (physical (metaSP+56)) 32
  have unlock := Writes.store (install (acquired s).mem (spills a low high)) alloc 1 0
  have saved := slots h
  refine ⟨h.sp,rfl,rfl,?_,fun hit => unlock.has (copied.has (start.has (h.space hit))),
    (saveAt saved).keep unlock,
    (filled h).unlock,_,_,start,copied,unlock⟩
  intro k hk
  simp at hk
  simp [result,acquired,RegMap.get,RegMap.set,hk]

end M0.Runtime.Metadata.Snapshot
