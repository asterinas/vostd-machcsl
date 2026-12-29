import M0.Runtime.Kspace.Record.Spec
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.Metadata.Steps
import Batteries.Tactic.OpenPrivate

/-! Assemble a log record from a constant string, module, source file
and source line. Its payload is the pointer and byte length directly. -/
namespace M0.Runtime.Kspace.Record
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open PadIntegral (core literal)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def headOps : List Instruction := rv_ops% header
def bodyOps : List Instruction := rv_ops% body
theorem headDecoded : header.map Site.instruction = headOps := by kernel_rfl
theorem bodyDecoded : body.map Site.instruction = bodyOps := by kernel_rfl

def moduleAddr := msgPC + 12 + 0x16000 + 0x76e
def fileAddr := msgPC + 30 + 0x18000 + (-0x4bf)
def payload : Stores :=
  [(stack+0xd0,1),(stack+0xd8,0),(stack+0xe0,fmt),(stack+0xe8,len),
   (stack+0xf0,moduleAddr),(stack+0xf8,0x10),(stack+0x100,fileAddr),(stack+0x108,0x38)]

def preparedRegs (r : RegMap) := (r.set 10 0xed).set 12 1
def marked (m : Memory) :=
  put (physical (stack+0x114)) 1 6 (put (physical (stack+0x110)) 4 0xed m)
def assembled (r : RegMap) :=
  let a := (((r.set 10 (msgPC+0x18000)).set 10 fmt).set 11 len).set 13 (msgPC+12+0x16000)
  let b := ((a.set 10 moduleAddr).set 11 0x10).set 12 (msgPC+30+0x18000)
  let c := ((b.set 12 fileAddr).set 13 0x38).set 10 ptr
  (c.set 1 (callPC+(-0x8000))).set 1 exitPC

variable {m : Memory} {r : RegMap}

theorem headerRun (space : Walk.StackSpace m) (sp : r.get 2 = stack) (six : r.get 11 = 6) :
    Early.run bodyPC ⟨r,m⟩ header imageBank = some (msgPC,⟨preparedRegs r,marked m⟩) ∧
    Word (marked m) (physical (ptr+68)) 1 6 ∧ Writes m (marked m) (physical ptr) 69 := by
  have line : Has m (physical (stack+0x110)) 4 :=
    Segment.narrow (space (by decide +kernel)) (by decide)
  have lvl : Has m (physical (stack+0x114)) 1 :=
    Segment.narrow (space (by decide +kernel)) (by decide)
  have flag := lvl.put (physical (stack+0x110)) 4 0xed
  refine ⟨?_,same flag _,?_⟩
  · apply Instruction.link headDecoded
    unfold headOps
    erw [literal 0xed,literal 1,
      Segment.store (op := .sw) (by decide +kernel) line 0xed (congrArg (· + 0x110) sp),
      Segment.store (op := .sb) (by decide +kernel) flag 6 (congrArg (· + 0x114) sp)
        (by change Store.sb.value (r.get 11) = _; rw [six]; rfl)]
    rfl
  refine ((Writes.store m (physical (stack+0x110)) 4 0xed).widen ?_ ?_).trans
    ((Writes.store _ (physical (stack+0x114)) 1 6).widen ?_ ?_)
  all_goals decide +kernel

theorem bodyRun (space : Walk.StackSpace m) (sp : r.get 2 = stack) (one : r.get 12 = 1) :
    Early.run msgPC ⟨r,m⟩ body imageBank =
      some (KA.writeLog,⟨assembled r,install m payload⟩) := by
  have slots := StackStores.ready payload space
  unfold payload at slots
  apply Instruction.link bodyDecoded
  unfold bodyOps
  erw [core 10 (msgPC+0x18000),Steps.addi fmt,literal len,core 13 (msgPC+12+0x16000),
    Segment.save slots (congrArg (·+0xd0) sp) (by exact one),
    Segment.save slots.tail (congrArg (·+0xd8) sp),
    Segment.save slots.tail.tail (congrArg (·+0xe0) sp),
    Segment.save slots.tail.tail.tail (congrArg (·+0xe8) sp),
    Steps.addi moduleAddr,literal 0x10,core 12 (msgPC+30+0x18000),Steps.addi fileAddr,
    literal 0x38,
    Segment.save slots.tail.tail.tail.tail (congrArg (·+0xf0) sp),
    Segment.save slots.tail.tail.tail.tail.tail (congrArg (·+0xf8) sp),
    Segment.save slots.tail.tail.tail.tail.tail.tail (congrArg (·+0x100) sp),
    Segment.save slots.tail.tail.tail.tail.tail.tail.tail (congrArg (·+0x108) sp),
    Steps.addi ptr (congrArg (·+0xd0) sp),M0.Runtime.Metadata.Borrow.call KA.writeLog]
  rfl

theorem message (space : Walk.StackSpace m) (sp : r.get 2 = stack) (six : r.get 11 = 6) :
    let t := install (marked m) payload
    Early.run bodyPC ⟨r,m⟩ (header ++ body) imageBank =
      some (KA.writeLog,⟨assembled (preparedRegs r),t⟩) ∧
    WriteLog.Place.Static t fmt len ∧ Writes m t (physical ptr) 69 := by
  obtain ⟨run,lvl,changes⟩ := headerRun space sp six
  have avail : Walk.StackSpace (marked m) := fun hit => changes.has (space hit)
  have slots := StackStores.ready payload avail
  have sep : (payload.map Prod.fst).Pairwise Borrow.disjoint := by decide +kernel
  have w := StackStores.footprint (marked m) payload (physical ptr) 64
  refine ⟨?_,⟨(StackStores.read slots sep 0 _ _).2,(StackStores.read slots sep 1 _ _).2,
      (StackStores.read slots sep 2 _ _).2,(StackStores.read slots sep 3 _ _).2,
      w.keep lvl (by decide +kernel)⟩,changes.trans (w.widen (Nat.le_refl _) (by omega))⟩
  exact Early.run_chain run (bodyRun (r := preparedRegs r) avail sp rfl)

end M0.Runtime.Kspace.Record
