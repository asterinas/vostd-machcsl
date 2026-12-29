import M0.Runtime.Metadata.Borrow.Commit.Spec
import M0.Runtime.Metadata.Borrow.Segment.Release
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! Both exits execute the release fence and clear the low byte of the
allocator lock. The other three bytes still form part of the lock word. -/
namespace M0.Runtime.Metadata.Borrow.Commit
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Pools
open Report (Word alloc)
open Choose (Lane pick pool cell)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

def releaseOps (p : PAddr) (baseReg : Reg := 21) : List Instruction :=
  Segment.releaseOps p baseReg 0

def updateOps (p : PAddr) : List Instruction :=
  [⟨p,p+2,.core (.simple (.lui 12 0xfffff))⟩,
   ⟨p+2,p+6,.core (.simple (.and 27 10 12))⟩,
   ⟨p+6,p+8,.core (.simple (.lui 10 1))⟩,
   ⟨p+8,p+10,.core (.simple (.add 10 10 27))⟩,
   ⟨p+10,p+12,.store .sd 11 10 0⟩]

def updated (r : RegMap) (a : PAddr) :=
  ((r.set 12 0xfffffffffffff000).set 27 a).set 10 (a+4096)

variable {m : Memory} {s : State} {c : Cursors} {r : RegMap} {k : Lane}

theorem unlock {baseReg : Reg} (p : PAddr) (base : r.get baseReg = KA.allocator)
    (hit : Has m alloc 1) (rest : List Instruction) :
    execute imageBank p ⟨r,m⟩ (releaseOps p baseReg ++ rest) =
      execute imageBank (p+8) ⟨r,put alloc 1 0 m⟩ rest := by
  have addr : r.get baseReg + BitVec.signExtend 64 0#12 = KA.allocator := by
    rw [base]; decide +kernel
  exact Segment.unlockAt (va := KA.allocator) p (by decide +kernel) hit addr rest

theorem update (p : PAddr) (h : Ready s c) (ok : pick c = some k) (rest : List Instruction) :
    execute imageBank p s (updateOps p ++ rest) =
      execute imageBank (p+12)
        ⟨updated s.regs (pool c k).tail,bumped s.mem k (pool c k).tail⟩ rest := by
  let a := (pool c k).tail
  have rounded : s.regs.get 10 &&& 0xfffffffffffff000 = a := by
    rw [h.value k ok]
    exact (h.aligned k).mask
  have addr : (updated s.regs a).get 11 + BitVec.signExtend 64 0#12 = cell k := by
    change s.regs.get 11 + 0#64 = _
    rw [BitVec.add_zero,h.slot k ok]
  have legalCell : legal (cell k) 8 imageBank = true := by cases k <;> decide +kernel
  simp only [updateOps,List.cons_append,List.nil_append]
  erw [PadIntegral.core 12 0xfffffffffffff000,Segment.mask a (by exact rounded),
    PadIntegral.core 10 4096,Segment.add (a+4096) (by exact BitVec.add_comm 4096 a),
    RegMap.set_set_same,Segment.store (op := .sd) legalCell (h.writable k) (a+4096) addr]
  rfl

theorem afterUpdate (h : Ready s c) (k : Lane) :
    Has (bumped s.mem k (pool c k).tail) alloc 1 ∧
    Word (put alloc 1 0 (bumped s.mem k (pool c k).tail)) alloc 4 0 :=
  release (h.whole.put _ _ _) (other h.held (by cases k <;> decide +kernel) _)

theorem footprint (m : Memory) (c : Cursors) :
    Writes m (changePool m c) alloc 64 := by
  unfold changePool
  cases pick c with
  | none => exact (Writes.store m alloc 1 0).widen (Nat.le_refl _) (by omega)
  | some k =>
    have write := Writes.store m (physical (cell k)) 8 ((pool c k).tail+4096)
    exact (write.widen (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)).trans
      ((Writes.store _ alloc 1 0).widen (Nat.le_refl _) (by omega))

end M0.Runtime.Metadata.Borrow.Commit
