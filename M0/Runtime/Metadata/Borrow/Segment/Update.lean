import M0.Runtime.Metadata.Borrow.Segment.Cell
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! One SD into a separately owned PTE. The proof also works for the
compressed encoding, whose next PC is only two bytes later. -/
namespace M0.Runtime.Metadata.Borrow.Segment.Cell
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation

set_option maxRecDepth 32768
set_option maxHeartbeats 950000

private theorem replaceBytes (old new : PAddr) :
    write (nthByte (n := 8) old) 0 8 new = nthByte (n := 8) new := by
  funext i
  by_cases h : i < 8
  · simp [write,h]
  simp only [write,Nat.zero_add,h,and_false,ite_false]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [nthByte,BitVec.getLsbD_extractLsb']
  rw [BitVec.getLsbD_of_ge old (8 * i + j) (by omega),BitVec.getLsbD_of_ge new (8 * i + j) (by omega)]

private theorem replace (s : State) (pa old new : PAddr) :
    put pa 8 new (Skip.withEntry pa old s).mem = (Skip.withEntry pa new s).mem := by
  simp [Skip.withEntry,put,Span.covers,Span.set,Span.offset,replaceBytes]

variable {bank : RamBank} {s : State} {pa pc pf new : PAddr} {xs : List Site} {rs : Reg}

theorem runStore (old : PAddr)
    (decoded : xs.map Site.instruction = [⟨pc,pf,.store .sd rs 10 0⟩])
    (access : legal (s.regs.get rs) 8 bank = true) (addr : physical (s.regs.get rs) = pa)
    (value : s.regs.get 10 = new) :
    Early.run pc (Skip.withEntry pa old s) xs bank = some (pf,Skip.withEntry pa new s) := by
  have slot : Has (Skip.withEntry pa old s).mem (physical (s.regs.get rs)) 8 :=
    ⟨old,(here s old access addr).2⟩
  apply Instruction.link decoded
  erw [Segment.store (op := .sd) access slot new (by simp) value]
  erw [addr,replace]
  rfl

end M0.Runtime.Metadata.Borrow.Segment.Cell
