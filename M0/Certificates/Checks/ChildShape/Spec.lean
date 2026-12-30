import M0.Certificates.Checks.NameBytes
import M0.Certificates.Family.Queries.Framed

/-! A child shape describes one linked FdtNode::children call by
its initial alignment, span, observed loads and final symbolic state.
Its parent, ordinal and number of siblings may all change. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL M0.Early Family Family.Queries

structure ChildShape where
  offset : Nat
  span : Nat
  body : Nat
  buckets : List (List Probe)
  final : ISA.Snapshot

namespace ChildShape

/-- Four bytes beyond the child leave room for the next token. A
different lower bound can always fall back to ordinary execution. -/
def initial (f : Child.Frame) (off span : Nat) : ISA.Snapshot :=
  -- Keep ra symbolic until the final returning block. The first
  -- iteration and loop back edge use different return addresses.
  let t := Pattern.start {f with ret := 0} (span+4)
  let regs := t.regs.set 1 (.reg 1)
  let cells := ⟨f.cursor,8,.ptr ⟨.body,Ascii.idx off⟩⟩ :: t.cells.tail
  ⟨KA.fdtChild,List.ofFn (fun i : Fin 32 => regs (BitVec.ofFin i)),cells⟩

def inputs (dt : File) (s : Child.Step) (off span : Nat) : Option Params := do
  let base := Fdt.word dt 8 + s.pos
  let names := Fdt.word dt 12
  let p ← parameters dt (base-off) (names/8*8) (Fdt.word dt 36 - s.pos - (span+4))
    0 0 0 (Fdt.word dt 8 + s.parent) (Fdt.word dt 36 - s.parent)
  return p.withBytes dt .body

def piece (x : ChildShape) (f : Child.Frame) : Piece :=
  ⟨initial f x.offset x.span,x.final,x.buckets,none⟩

def blocks (x : ChildShape) := x.body+1

def checked (x : ChildShape) (f : Child.Frame) : Bool :=
  (x.piece f).checked (Child.writable f) x.body

def caller (f : Child.Frame) := Regs.init.set 1 (.lit f.ret)

/-- Both ends are compared with the ordinary iterator contract,
including the exact caller-selected cursor and output record. -/
def fits (x : ChildShape) (img : Image) (dt : File) (f : Child.Frame) (s : Child.Step) : Bool :=
  match inputs dt s x.offset x.span with
  | none => false
  | some p =>
    let code := x.piece f
    let d := raw dt (roBytes img) (Child.writable f)
    let entry := Piece.instantiate p (caller f) code.initial
    let last := Piece.instantiate p (caller f) code.final
    s.blocks == x.blocks &&
      ISA.same (Cut.freeze KA.fdtChild entry) (Cut.freeze KA.fdtChild (Child.start f s dt)) &&
      code.accepts p (scanMask dt) d &&
      match Family.run (scanMask dt) d x.final.pc last 1 with
      | none => false
      | some (pc,t) => pc == f.ret && decide (Child.Answer f s dt t)

end ChildShape
end M0.Runtime.Reloc.Pattern
