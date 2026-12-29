import M0.Certificates.Family.Queries.Piece
import M0.Certificates.Checks.ISA.Iterator

/-! The extension-mask update and the diagnostic counter only access
the stack. Calculate their endpoints independently of the CPU slot. -/
namespace M0.Runtime.Reloc.Pattern.ISA.MaskUpdate
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open Family.Queries Feature

set_option maxHeartbeats 9600000
set_option maxRecDepth 65536

def mask (seen : Bool) : Facts :=
  let lo := Arg.literal (if seen then 0x27e5c80011ad else 0xfffffffffc2111ad)
  let hi := Arg.literal (if seen then 0x20250090 else 0x3ffffffffff)
  [⟨0x3cd8,8,lo⟩,⟨0x3ce0,8,hi⟩,⟨0x3cf0,8,lo⟩,⟨0x3cf8,8,hi⟩]

def before (seen : Bool) : Snapshot := {output with cells := mask seen ++ output.cells}

def after : Snapshot :=
  let lo := Arg.literal 0x27e5c80011ad
  let hi := Arg.literal 0x20250090
  let regs := output.regs |>.set 25 hi |>.set 19 lo |>.set 10 (.lit ⟨.tailRoom,followingRoom⟩) |>.set 11 lo
  let cells := [Fact.mk 0x3cf8 8 hi,⟨0x3ce0,8,hi⟩,⟨0x3cf0,8,lo⟩,⟨0x3cd8,8,lo⟩,
    ⟨0x3e68,8,.literal 116⟩,⟨0x3e48,8,.literal 111⟩] ++ output.cells.take 10 ++ output.cells.drop 12
  ⟨Counter.pc,regs,cells⟩

def piece (seen : Bool) : Piece := ⟨before seen,after,[],none⟩

theorem checked (seen : Bool) : (piece seen).checked (fun k => k < 0x3ee8) 1 = true := by
  cases seen <;> kernel_rfl

theorem initial (p : Params) (seen : Bool) :
    invariant (output.cut p) seen = (before seen).cut p := by
  simp only [before,Snapshot.cut,Snapshot.state,State.eval,Cut.freeze,invariant,List.map_append]
  cases seen <;> simp only [Feature.masked,Masks.cells,Masks.seen,Masks.initial,Masks.reference,mask,List.map_cons,List.map_nil,Fact.eval,Arg.literal,Arg.eval,
    Word.const_eval,KernelInit.Isa.low,KernelInit.Isa.high,ite_true,ite_false,Bool.false_eq_true]

def result (r : Regs) (cs : Cells) (left : PAddr) : Cut :=
  let s := Counter.bumped r cs left 0
  let t := s.regs |>.set 10 (.lit Counter.cursor) |>.set 1 (.lit (PcRel.upper (rv_pc% KA.extensionInit [64]) KA.peekU32))
    |>.set 1 (.lit (rv_pc% KA.extensionInit [66])) |>.set 11 (.lit left) |>.set 12 (.lit 4)
  Cut.freeze (if left.ult 4 then (rv_pc% KA.peekU32 [17]) else (rv_pc% KA.peekU32 [3]))
    ⟨t,s.cells.tail⟩

theorem resume_eq (img : Image) (dt : File) (r : Regs) (cs : Cells) (left : PAddr) :
    Counter.resume img dt r cs left 0 = some (result r cs left) := by
  simp only [Counter.resume,Reloc.run,Counter.step_count,Option.bind_some]
  kernel_rfl

def counter (c : Cut) : Option Cut := do
  guard (c.pc == Counter.pc && decide (c.model.regs.get 2 = .lit Counter.sp) &&
    decide (c.model.regs.get 8 = .lit Counter.cursor))
  guard (decide (Reloc.peek 0x3d80 1 c.cells = some (.lit 0)))
  let some (.lit left) := Reloc.lookup 0x3d40 8 c.cells | none
  return result c.model.regs c.cells left

theorem counter_eq (img : Image) (dt : File) (c : Cut) :
    Counter.nextCut img dt c = counter c := by
  unfold Counter.nextCut counter
  simp only [resume_eq]
  rfl

def valid (p : Params) :=
  (counter (after.cut p)).any fun t => covers t (invariant (resume.cut p) true)

theorem update_eq (img : Image) (dt : File) (p : Params) (seen : Bool) :
    Feature.update img dt (output.cut p) (resume.cut p) seen = valid p := by
  have step : Family.advance (Family.scanMask dt) (Feature.data img dt)
      ((before seen).cut p) 1 = some (after.cut p) :=
    Piece.correct (s := piece seen) (p := p) (checked seen) rfl
  unfold Feature.update
  rw [initial,step]
  exact congrArg (fun x : Option Cut => x.any fun t => covers t (invariant (resume.cut p) true))
    (counter_eq img dt _)

end M0.Runtime.Reloc.Pattern.ISA.MaskUpdate
