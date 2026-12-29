import M0.Code.Advance
import M0.Runtime.FrameAllocator.Take.Save
import M0.Runtime.Metadata.Snapshot.Proof

/-! Under the allocator lock the code reads all four endpoints
before overwriting the Option tag. The release byte restores the
whole lock word. No additional allocation occurs. -/
namespace M0.Runtime.FrameAllocator.Take
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Allocation Metadata Metadata.Borrow Pools
open PadIntegral (Read load branch)
open Report (Word alloc)
open Snapshot (acquired spillsAt)

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

def readOps : List Instruction := rv_ops% read
def cacheOps : List Instruction := rv_ops% cache

theorem decodeTake : take.map Site.instruction =
    Snapshot.testOpsAt lockPC ++ (readOps ++ (Commit.releaseOps releasePC 10 ++ cacheOps)) :=
  by kernel_rfl

def held (s : State) := acquired (setup s)

def cleared (s : State) := put (alloc+8) 8 0 (held s).mem

def released (s : State) := put alloc 1 0 (cleared s)

def loadedRegs (s : State) (a : Arena) (low high : PAddr) :=
  let r := ((held s).regs.set 16 1).set 13 a.lowBase
  ((r.set 12 a.highBase).set 15 low).set 14 high

def result (s : State) (a : Arena) (low high : PAddr) : State :=
  ⟨loadedRegs s a low high,install (released s) (spillsAt (stack+32) a low high)⟩

variable {s : State} {a : Arena} {low high : PAddr}

theorem acquire (h : Ready s a low high) : lock.run (setup s) = some ((rv_next% lockPC [1]),held s) :=
  Snapshot.takeLockAt lockPC amo rfl rfl (setupFields h).flag

theorem beforeRelease (h : Ready s a low high) :
    Has (cleared s) alloc 1 ∧ Word (released s) alloc 4 0 :=
  let f := (setupFields h).acquire
  Allocation.release (f.whole.put _ _ _) (other f.flag (by decide +kernel) _)

theorem removed (h : Ready s a low high) : Word (released s) (alloc+8) 8 0 :=
  other (same ⟨_,(setupFields h).acquire.active⟩ 0) (by decide +kernel) _

theorem lockWrites (s : State) : Writes (setup s).mem (released s) alloc 16 := by
  have a := Writes.store (setup s).mem alloc 4 1
  have b := Writes.store (held s).mem (alloc+8) 8 0
  have c := Writes.store (cleared s) alloc 1 0
  exact (a.widen (Nat.le_refl _) (by omega)).trans
    ((b.widen (by decide +kernel) (by decide +kernel)).trans
      (c.widen (Nat.le_refl _) (by omega)))

theorem cacheReady (h : Ready s a low high) :
    CanStore (released s) (spillsAt (stack+32) a low high) :=
  StackStores.ready _ (fun hit => (lockWrites s).has ((setupWrites s).has (h.space hit)))

theorem runTake (h : Ready s a low high) : Early.run (rv_next% lockPC [1]) (held s) take imageBank =
    some (exitPC,result s a low high) := by
  apply Instruction.link decodeTake
  apply (Snapshot.checkAt lockPC (setup s) _).trans
  have f := (setupFields h).acquire
  have active : Read imageBank (held s).mem (KA.allocator+8) 8 1 :=
    ⟨by decide +kernel,f.active⟩
  have base : Read imageBank (held s).mem (KA.allocator+16) 8 a.lowBase :=
    ⟨by decide +kernel,f.base⟩
  have second : Read imageBank (held s).mem (KA.allocator+32) 8 a.highBase :=
    ⟨by decide +kernel,f.second⟩
  have cursor : Read imageBank (held s).mem (KA.allocator+48) 8 low :=
    ⟨by decide +kernel,f.cursor⟩
  have last : Read imageBank (held s).mem (KA.allocator+56) 8 high :=
    ⟨by decide +kernel,f.last⟩
  have slots := cacheReady h
  unfold spillsAt at slots
  simp only [readOps,List.cons_append,List.nil_append]
  erw [load (op := .ld) (x := 1) active,
    load (op := .ld) (x := a.lowBase) base,load (op := .ld) (x := a.highBase) second,
    load (op := .ld) (x := low) cursor,load (op := .ld) (x := high) last,
    Segment.store (op := .sd) active.1 ⟨_,active.2⟩ 0,
    branch (dest := (rv_next% loaded [6])+0x30c) false (by decide +kernel) (by rfl) (by kernel_rfl),
    Commit.unlock releasePC (baseReg := 10) (r := loadedRegs s a low high)
      rfl (beforeRelease h).1 cacheOps]
  unfold cacheOps
  erw [Segment.save slots,Segment.save slots.tail,Segment.save slots.tail.tail,
    Segment.save slots.tail.tail.tail]
  rfl

private theorem assemble {m n z : Memory}
    (h : Ready s a low high)
    (save : Writes s.mem m Caller.first 104) (clear : Writes m n alloc 16)
    (cache : Writes n z (physical (stack+32)) 32)
    (slots : Saved (called s.regs) m) (saved : Cached z a low high)
    (flag : Word n alloc 4 0) (empty : Word n (alloc+8) 8 0) :
    Post s ⟨loadedRegs s a low high,z⟩ a low high := by
  have shape := (save.toShape.trans clear.toShape).trans cache.toShape
  refine ⟨rfl,rfl,rfl,?_,(slots.keep clear).keep cache,fun hit => shape.has (h.space hit),
    saved,cache.keep flag (by decide +kernel),cache.keep empty (by decide +kernel),
    m,n,save,clear,cache⟩
  intro k hk
  simp at hk
  simp [loadedRegs,held,Snapshot.acquired,setup,pushed,RegMap.get,RegMap.set,hk]

theorem postOf (h : Ready s a low high) : Post s (result s a low high) a low high := by
  have cached := Snapshot.saveAt (cacheReady h)
  have write := StackStores.footprint (released s) (spillsAt (stack+32) a low high)
    (physical (stack+32)) 32
  exact assemble h (setupWrites s) (lockWrites s) write (setupSaved h) cached (beforeRelease h).2 (removed h)

end M0.Runtime.FrameAllocator.Take
