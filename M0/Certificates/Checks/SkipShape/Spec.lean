import M0.Certificates.Checks.NameBytes
import M0.Certificates.Checks.Sweep.Code
import M0.Certificates.Family.Queries.Framed

/-! Reuse a skip_node call for siblings with arbitrary register values,
stack contents, token offsets and remaining lengths. The proposed span
only sets a lower bound for comparisons during symbolic execution. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL M0.Early Family Family.Queries

structure SkipFrame where
  stack : Nat
  cursor : Nat
  ret : PAddr
  alignment : Nat
  room : Nat

structure SkipShape where
  frame : SkipFrame
  blocks : Nat
  buckets : List (List Probe)
  final : ISA.Snapshot

variable [Stack.Window]

/-- At the first token check the prologue has made six stack writes.
The four callee-saved values use free variables for registers whose
current values are fixed by the calling convention at this point. -/
def SkipFrame.initial (f : SkipFrame) : ISA.Snapshot :=
  let r : Bank := fun
    | 1 => .literal f.ret
    | 2 => .literal (Stack.addr f.stack)
    | 8 => .literal (Stack.addr f.cursor)
    | 9 => .literal KA.deviceTree
    | 10 => .lit ⟨.remaining,Ascii.idx f.room⟩
    | 18 => .ptr ⟨.body,Ascii.idx f.alignment⟩
    | i => .reg i
  ⟨Sweep.startPC,List.ofFn (fun i : Fin 32 => r (BitVec.ofFin i)),
    [⟨f.stack+8,4,.literal 1⟩,⟨f.stack+40,8,.reg 8⟩,⟨f.stack+48,8,.reg 9⟩,
     ⟨f.stack+56,8,.reg 10⟩,⟨f.stack+64,8,.reg 18⟩,⟨f.stack+72,8,.literal f.ret⟩]⟩

def SkipFrame.inputs (f : SkipFrame) (dt : File) (c : Cut) : Option Params := do
  let some (Value.ptr addr) := c.regs[18]? | none
  let some (Value.lit left) := c.regs[10]? | none
  let base := addr.toNat
  let p ← parameters dt (base-f.alignment) (Fdt.word dt 12/8*8) (left.toNat-f.room)
    0 0 0 0 0
  return p.withBytes dt .body

namespace SkipShape

def piece (x : SkipShape) : Piece := ⟨x.frame.initial,x.final,x.buckets,none⟩

/-- One complete word per final slot is a proposal. The small
execution must prove every actual store stays in this footprint. -/
def writes (x : SkipShape) (j : Nat) : Bool :=
  x.final.cells.any (fun c => decide (c.pos ≤ j ∧ j < c.pos+8))

def permitted (x : SkipShape) (d : Data) :=
  x.final.cells.all (fun c => (List.range 8).all (fun i => d.writable (c.pos + i)))

def checked (x : SkipShape) := x.piece.checked x.writes x.blocks

def caller (c : Cut) : Option Regs := do
  let a ← c.cells[1]?
  let b ← c.cells[2]?
  let e ← c.cells[3]?
  let f ← c.cells[4]?
  return (((c.model.regs.set 8 a.value).set 9 b.value).set 10 e.value).set 18 f.value

def applyAt (x : SkipShape) (dt : File) (h : Mask) (d : Data) (c : Cut) : Option Cut := do
  let p ← x.frame.inputs dt c
  let σ ← caller c
  let ys := c.cells.drop 6
  let a := x.frame.initial
  if ISA.same c (Piece.attach p σ a ys) && x.permitted d &&
      Frame.covers x.writes (Piece.instantiate p σ a).cells
        (Piece.instantiate p σ x.final).cells ys &&
      x.piece.accepts p h {d with writable := x.writes}
  then some (Piece.attach p σ x.final (ys.filter (Frame.outside x.writes)))
  else none

end SkipShape
end M0.Runtime.Reloc.Pattern
