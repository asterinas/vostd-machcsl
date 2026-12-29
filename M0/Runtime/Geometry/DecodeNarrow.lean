import M0.Runtime.Geometry.DecodeWord
import M0.Runtime.Metadata.Steps
import M0.Code.Project

/-! Execute the FDT iterator's one-cell routine for either field.
The two cursor words are the only writes, and each increment is four. -/
variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Decode
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions
open M0.Runtime.Geometry.BigEndian M0.Runtime.Allocation
open Fdt (Cells Widths)

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

namespace Narrow
open Metadata Metadata.Borrow M0.Rust.PostFdt

abbrev base := reader .one
def sites := rv_sites% Blocks.extraSnapshot [base,(rv_pc% Blocks.fdtU32 [21])]
private def ops := rv_ops% sites

private theorem flat : program.flatten [base,(rv_pc% Blocks.fdtU32 [3])] = some sites := by kernel_rfl

variable {b : BootConfig} {r : RegMap} {m : Memory} {ptr : PAddr} {x : Four}

private theorem combine {pc npc : PAddr} {d rs rt : Reg} {bank : RamBank}
    {xs : List Instruction} (v : PAddr) (eq : r.get rs ||| r.get rt = v := by rfl)
    (nz : d ≠ 0 := by decide) :
    Instruction.execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.or d rs rt)⟩::xs) =
      Instruction.execute bank npc ⟨r.set d v,m⟩ xs := by
  apply PadIntegral.core
  simp only [Action.compute,checkedWrite,ite_eq_left nz,applyWord_eq,eq]

def result (r : RegMap) (f : Field) (ptr : PAddr) (x : Four) : RegMap :=
  let v := (((r.set 11 (f.total .one)).set 12 4).set 12 ptr).set 13 (u x.c)
  let w := ((v.set 14 (x.d.signExtend 64)).set 15 (u x.a)).set 16 (u x.b)
  let z := ((w.set 17 f.rest).set 12 (ptr+4)).set 11 x.low
  let a := ((z.set 13 (u x.c <<< 8)).set 16 (u x.b <<< 16)).set 14 x.top
  let d := (a.set 11 (x.low ||| (u x.c <<< 8))).set 13 (x.top ||| (u x.b <<< 16))
  (d.set 11 x.raw).set 10 1

theorem run (p : Plan b allowHigh) (f : Field) (arg : r.get 10 = cursor)
    (link : r.get 1 = f.link32) (c : Cursor m ptr (f.total .one))
    (bytes : Quartet b.ram m ptr x) :
    program.run b.ram base ⟨r,m⟩ 2 =
      some (f.link32,⟨result r f ptr x,after m (ptr+4) f.rest⟩) := by
  have enough : bcond .BLTU (f.total .one) 4 = false := by
    rcases f with ⟨(_|_)⟩ | _ <;> rfl
  have sub : f.total .one + (-4) = f.rest := by rcases f with ⟨(_|_)⟩ | _ <;> rfl
  have aligned : jumpPc f.link32 = f.link32 := by rcases f with ⟨(_|_)⟩ | _ <;> decide +kernel
  apply Replay.Program.of_sites flat
  apply Instruction.link (ops := ops) (by kernel_rfl)
  unfold ops
  erw [PadIntegral.load (op := .ld) (x := f.total .one) ⟨p.legal (cursor+8) 8,c.len⟩
         (by exact congrArg (·+8) arg),
    PadIntegral.literal 4,
    PadIntegral.branch (dest := rv_pc% Blocks.fdtU32 [21]) false (by decide +kernel) (by exact enough) (by kernel_rfl),
    PadIntegral.load (op := .ld) (x := ptr) ⟨p.legal cursor 8,c.address⟩
      (by change r.get 10 + 0 = _; erw [arg,BitVec.add_zero]),
    PadIntegral.load (op := .lbu) (x := x.c) ⟨bytes.c.legal,bytes.c.byte⟩,
    PadIntegral.load (op := .lb) (x := x.d) ⟨bytes.d.legal,bytes.d.byte⟩,
    PadIntegral.load (op := .lbu) (x := x.a) ⟨bytes.a.legal,bytes.a.byte⟩,
    PadIntegral.load (op := .lbu) (x := x.b) ⟨bytes.b.legal,bytes.b.byte⟩,
    Steps.addi f.rest (by change f.total .one + (-4) = _; exact sub),
    Steps.addi (ptr+4),
    PadIntegral.core 11 x.low (by simp only [Action.compute,applyWord_eq,checkedWrite]; rfl),
    Segment.shl (u x.c <<< 8),
    Segment.shl (u x.b <<< 16),
    Steps.alu x.top,
    combine (x.low ||| (u x.c <<< 8)),
    combine (x.top ||| (u x.b <<< 16)),
    combine x.raw,
    Segment.store (op := .sd) (p.legal cursor 8) ⟨_,c.address⟩ (ptr+4)
      (by change r.get 10 + 0 = _; erw [arg,BitVec.add_zero]),
    Segment.store (op := .sd) (p.legal (cursor+8) 8)
      (Has.put ⟨_,c.len⟩ pos 8 (ptr+4)) f.rest (by exact congrArg (·+8) arg),
    PadIntegral.literal 1]
  exact PadIntegral.jump (by change jumpPc (r.get 1) = _; rw [link,aligned])

end Narrow
end M0.Runtime.Geometry.Decode
