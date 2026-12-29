import M0.Runtime.PadIntegral.Steps
import M0.Runtime.Allocation.Instructions

/-! The projection to instructions erases only decoding witnesses. These
steps consume ordinary memory facts without fixing the frame layout. -/
namespace M0.Runtime.Metadata.Borrow.Segment
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)

variable {pc npc : PAddr} {m : Memory} {r : RegMap} {rest : List Instruction}
    {rs rt d : Reg} {k : BitVec 12} {va : PAddr} {bank : RamBank}

theorem store {op : Store} (ok : legal va op.width bank = true)
    (h : Has m (physical va) op.width) (v : BitVec (8*op.width))
    (addr : r.get rs + k.signExtend 64 = va := by rfl)
    (val : op.value (r.get rt) = v := by rfl) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.store op rs rt k⟩::rest) =
      execute bank npc ⟨r,put (physical va) op.width v m⟩ rest := by
  rw [execute,ite_eq_left rfl,Allocation.store (op := op) addr rfl ok h,Option.bind_some,val]

theorem deref {x : PAddr} (h : PadIntegral.Read bank m va 8 x)
    (addr : r.get rs = va := by rfl) (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.load .ld d rs 0⟩::rest) =
      execute bank npc ⟨r.set d x,m⟩ rest := by
  apply PadIntegral.load (op := .ld) (x := x) h _ nz
  change r.get rs + 0#64 = _
  rw [BitVec.add_zero,addr]

end M0.Runtime.Metadata.Borrow.Segment
