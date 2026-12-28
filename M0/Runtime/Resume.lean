import M0.Runtime.TailMemoryBase
import M0.Runtime.Execute

/-! Evaluate the register inputs to the search without repeatedly executing
earlier FDT parser moves. Each snapshot is extensionally the original map.
The spill slots use the register values from the same parser return. -/

namespace M0.Runtime
open MachCSL LeanRV64D Replay Rust.Fdt

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private def moves (h : Header) (r : RegMap) : List Move → Frozen
  | [] => freeze r
  | m :: ms => moves h (freeze (m.next h r)).read ms

private theorem moves_eq (h : Header) (r : RegMap) (ms : List Move) :
    (moves h r ms).read = Rust.Fdt.run h r ms := by
  induction ms generalizing r with
  | nil => simp [moves, Rust.Fdt.run]
  | cons m ms ih => rw [moves, freeze_eq, ih, Rust.Fdt.run]

def parsed (r : RegMap) (h : Header) : Frozen :=
  let size := (moves h r sizeMoves).read
  let checked := (moves h (size.set 13 40) magicMoves).read
  let body := (moves h (saveRegs checked) bodyMoves).read
  freeze (restoreRegs (magicReg body) (r.get 8) (r.get 9))

theorem parsed_eq (r : RegMap) (h : Header) :
    (parsed r h).read = returnRegs r h := by
  simp only [parsed, moves_eq, freeze_eq]
  rfl

namespace Input
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def resume (img : Image) (f : RegFile) : Early.State :=
  let old := (freeze (firstRegs f)).read
  let q := (parsed (Rust.fdtRegsAt pa old) (Dtb.byte dt)).read
  let after := Rust.PostFdt.exitRegs pa q (record pa dt)
  let r := (freeze (Chosen.regs pa after)).read
  ⟨(freeze (Find.regs pa dt r)).read, i.tailSpans k img (f .x1) r q⟩

theorem resume_eq (img : Image) (f : RegFile) :
    i.resume k img f =
      ⟨Find.regs pa dt (atChosen pa dt f), i.tailMem k img f (atChosen pa dt f) (firstRegs f)⟩ := by
  simp only [resume, freeze_eq, parsed_eq]
  rfl

end Input
end M0.Runtime
