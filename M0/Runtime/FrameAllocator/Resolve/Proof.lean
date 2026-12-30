import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.Resolve.Spec
import M0.Runtime.Metadata.Unused.Check
import Batteries.Tactic.OpenPrivate

namespace M0.Runtime.FrameAllocator.Resolve
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation
open PadIntegral (Read core branch literal load jump)
open FrameMeta (trackedStart)
open private M0.Runtime.Metadata.Unused.shift from M0.Runtime.Metadata.Unused.Check

set_option maxRecDepth 65536
set_option maxHeartbeats 520000

private def commonOps := rv_ops% common
private def upperOps := rv_ops% upper
private def successOps := rv_ops% success
private def errorOps := rv_ops% error

variable {s : State} {b : BootConfig} {dst a ra : PAddr}

def checked (s : State) (bound : PAddr) := s.set 12 bound

theorem checkLower (h : Ready b s dst a ra) :
    Early.run entry s common imageBank = some (if below b a then missPC else upperPC,
      checked s (trackedStart b)) := by
  have aligned : s.regs.get 11 <<< 52 = 0 := by rw [h.arg]; exact M0.Runtime.Metadata.Unused.shift h.aligned
  have test : bcond .BLTU (s.regs.get 11) (trackedStart b) = below b a := by
    rw [h.arg]
    simp [bcond,BitVec.ult_eq_decide,below,BitVec.lt_def]
  have data : Read imageBank s.mem KA.minPaddr 8 (trackedStart b) :=
    ⟨by decide +kernel,h.pub.beginAt⟩
  apply Instruction.link (ops := commonOps) (by kernel_rfl)
  unfold commonOps
  erw [Segment.shl 0 (by exact aligned),branch (dest := testPC) true (by decide +kernel) (by rfl)
    (by kernel_rfl),core 12 (PcRel.upper testPC KA.minPaddr),load (op := .ld) (x := trackedStart b) data,
    branch (dest := missPC) (below b a) (by decide +kernel) (by exact test) (by kernel_rfl)]
  erw [RegMap.set_set_same,RegMap.set_set_same]
  rfl

theorem checkUpper (h : Ready b s dst a ra) :
    Early.run upperPC (checked s (trackedStart b)) upper imageBank =
      some (if above b a then missPC else hitPC,checked s b.limit) := by
  have test : bcond .BGEU (s.regs.get 11) b.limit = above b a := by
    rw [h.arg]
    apply Bool.eq_iff_iff.mpr
    simp [bcond,BitVec.ult_eq_decide,above,BitVec.le_def]
  have data : Read imageBank s.mem KA.maxPaddr 8 b.limit :=
    ⟨by decide +kernel,h.pub.endAt⟩
  apply Instruction.link (ops := upperOps) (by kernel_rfl)
  unfold upperOps checked Early.State.set
  erw [core 12 (PcRel.upper upperPC KA.maxPaddr),load (op := .ld) (x := b.limit) data,
    branch (dest := missPC) (above b a) (by decide +kernel) (by exact test) (by kernel_rfl)]
  erw [RegMap.set_set_same,RegMap.set_set_same]
  rfl

def hitMemory (dst a : PAddr) (m : Memory) :=
  put (physical dst) 1 0 (put (physical (dst+8)) 8 (Unused.cursor a) m)

/-- Both get_slot and get_from_unused return the same tagged pointer.
Writes to the descriptor between lookup and return may change the memory. -/
theorem Output.result {m n : Memory} (out : Output dst m) (shape : Shape m n) (a : PAddr) :
    Writes n (hitMemory dst a n) (physical dst) 16 ∧ Found (hitMemory dst a n) dst a := by
  have off := out.last
  have tag := (shape.has out.byte).put (physical (dst+8)) 8 (Unused.cursor a)
  refine ⟨?_,⟨out.tag,same tag 0⟩,out.value,other
    (same (shape.has out.ptr) (Unused.cursor a)) (by unfold apart; omega) _⟩
  exact ((Writes.store n (physical (dst+8)) 8 (Unused.cursor a)).widen (by omega)
    (by omega)).trans ((Writes.store _ (physical dst) 1 0).widen (Nat.le_refl _) (by omega))

def found (b : BootConfig) (s : State) (dst a : PAddr) : State :=
  let r := (((s.regs.set 12 b.limit).set 13 (-1)).set 11 (a >>> 6)).set 13 Setup.metaBase
  ⟨r.set 11 (Unused.cursor a),hitMemory dst a s.mem⟩

theorem onHit (h : Ready b s dst a ra) (f : Slot.Frame b a) :
    Early.run hitPC (checked s b.limit) success imageBank = some (ra,found b s dst a) ∧
      Post b s (found b s dst a) dst a := by
  have ready := h.out.byte.put (physical (dst+8)) 8 (Unused.cursor a)
  constructor
  · have shift : s.regs.get 11 >>> 6 = a >>> 6 := by rw [h.arg]
    have base : (-1 : PAddr) <<< 45 = Setup.metaBase := by decide +kernel
    have ret : jumpPc (s.regs.get 1) = ra := by rw [h.ret,h.even]
    apply Instruction.link (ops := successOps) (by kernel_rfl)
    unfold successOps checked Early.State.set
    erw [literal (-1),Segment.shr (a >>> 6) (by exact shift),
      Segment.shl Setup.metaBase (by exact base),Segment.add (Unused.cursor a),
      Segment.store (op := .sd) h.out.value h.out.ptr (Unused.cursor a) (congrArg (·+8) h.dest),
      Segment.store (op := .sb) h.out.tag ready 0 (by exact (BitVec.add_zero _).trans h.dest),
      jump (dest := ra) (by exact ret)]
    rfl
  obtain ⟨writes,ptr⟩ := h.out.result (.refl _) a
  refine ⟨?_,writes,.inl ⟨f,ptr⟩⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  simp only [found,RegMap.set,RegMap.get,ite_eq_right hi.1,ite_eq_right hi.2.1,
    ite_eq_right hi.2.2]

def missed (s : State) (dst bound : PAddr) : State :=
  ⟨((s.regs.set 12 bound).set 11 4).set 12 1,
    put (physical dst) 1 1 (put (physical (dst+1)) 1 4 s.mem)⟩

theorem onMiss (bound : PAddr) (h : Ready b s dst a ra) (f : ¬ Slot.Frame b a) :
    Early.run missPC (checked s bound) error imageBank = some (ra,missed s dst bound) ∧
      Post b s (missed s dst bound) dst a := by
  have ready := h.out.byte.put (physical (dst+1)) 1 4
  constructor
  · have ret : jumpPc (s.regs.get 1) = ra := by rw [h.ret,h.even]
    apply Instruction.link (ops := errorOps) (by kernel_rfl)
    unfold errorOps checked Early.State.set
    erw [literal 4,Segment.store (op := .sb) h.out.err h.out.cause 4 (congrArg (·+1) h.dest),
      literal 1,Segment.store (op := .sb) h.out.tag ready 1 (by exact (BitVec.add_zero _).trans h.dest),
      jump (dest := ra) (by exact ret)]
    rfl
  have off := h.out.second
  refine ⟨?_,?_,.inr ⟨f,⟨h.out.tag,same ready 1⟩,h.out.err,other
    (same h.out.cause 4) (by unfold apart; omega) _⟩⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp only [missed,RegMap.set,RegMap.get,ite_eq_right hi.1,ite_eq_right hi.2.1]
  exact ((Writes.store s.mem (physical (dst+1)) 1 4).widen (by omega)
    (by omega)).trans ((Writes.store _ (physical dst) 1 1).widen (Nat.le_refl _) (by omega))

end M0.Runtime.FrameAllocator.Resolve
