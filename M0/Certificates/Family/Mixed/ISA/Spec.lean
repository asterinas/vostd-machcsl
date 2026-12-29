import M0.Certificates.Family.Queries.Framed
import M0.DeviceTree.ISA.Isa
import M0.Certificates.Checks.Instance

/-! A reusable proof for the inner extension scan. The caller supplies
the actual property offset, byte length and observed loads. Neither the
surrounding CPU layout nor the number of nodes is part of the key. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family Family.Queries
open Pattern Pattern.ISA

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

namespace Scan

/-- The ELF tests riscv,isa-extensions first. Its list parser uses a
different input slice and branches to the common intersection with
the words already in registers. -/
def listEntry := rv_pc% KA.extensionInit [250]
def listExit := rv_pc% KA.extensionInit [594]

/-- Both parsers can call the UTF-8 validator. Its result is stored in
a different temporary in the list arm. Keep the original write set
for the legacy parser. -/
def writable (list : Bool) (j : Nat) : Bool :=
  if list then
    (Isa.off-0x80 ≤ j && j < Isa.off) || (Isa.off+0x40 ≤ j && j < Isa.off+0x48) ||
      (Isa.off+0x248 ≤ j && j < Isa.off+0x260)
  else Isa.writable j

/-- Only the pointer into the property moves. Preserve its low three
bits so that a single proof covers all moves with the same alignment. -/
def params (src : File) (pos : Nat) : Option Params :=
  parameters src (pos / 8 * 8) 0 0 0 0 0 0 0

/-- Use only the live stack slots and registers at the parser entry.
The remaining registers are arbitrary, including pointers saved by
the caller. The actual entry state must agree with all these facts. -/
def seed (size bias : Nat) (list := false) : Snapshot :=
  let regs := (((Bank.set Arg.reg 2 (.literal KernelInit.frameSP)).set 9 (.literal 1)).set
    22 (.literal Isa.table)).set 27 (.literal 4)
  let cell := fun i v => Fact.mk (Isa.off + i) 8 (.literal v)
  let pos := if list then 0x1e8 else 0x128
  let fixed := if list then [] else
    [cell 0x50 0x32337672, cell 0x58 0x5f0000005f, cell 0x60 0xb20]
  ⟨if list then listEntry else Isa.entry, List.ofFn (fun i : Fin 32 => regs (BitVec.ofFin i)),
   ⟨Isa.off+pos,8,.ptr ⟨.body,BitVec.ofNat 64 bias⟩⟩ ::
    cell (pos + 8) (BitVec.ofNat 64 size) :: fixed⟩

/-- Use the two words the ELF itself selected rather than performing
a second property lookup. The binding is checked against the entry. -/
def arguments (c : Cut) : Option (Nat × Nat) := do
  let pos := Isa.off + (if c.pc == listEntry then 0x1e8 else 0x128)
  let .ptr base ← Reloc.lookup pos 8 c.cells | none
  let .lit size ← Reloc.lookup (pos + 8) 8 c.cells | none
  return (base.toNat,size.toNat)

end Scan

structure Scan where
  isList : Bool
  size : Nat
  bias : Nat
  count : Nat
  buckets : List (List Pattern.Probe)
  final : Snapshot

namespace Scan

def piece (s : Scan) : Piece := ⟨seed s.size s.bias s.isList,s.final,s.buckets,none⟩

def checked (s : Scan) : Bool :=
  (s.final.pc == listExit || s.final.pc == Isa.exitPC) &&
    s.piece.checked (writable s.isList) s.count

/-- Keep caller stack facts outside the parser's writes, except those
already in the local proof. Reordering facts is a projection checked
by `covers`, not a change to stack memory. -/
def saved (s : Scan) (p : Params) (c : Cut) : Cells :=
  let localCells := (Piece.instantiate p c.model.regs s.piece.initial).cells
  c.cells.filter fun y => Frame.outside (writable s.isList) y && Frame.separate localCells y

def applyAt (s : Scan) (img : Image) (src : File) (h : Mask) (c : Cut) : Option Cut := do
  let (pos,_) ← arguments c
  let p ← params src pos
  let σ := c.model.regs
  let ys := s.saved p c
  if Feature.covers c (Piece.attach p σ s.piece.initial ys) &&
      s.piece.accepts p h {(framed img src) with writable := writable s.isList} then
    some (Piece.attach p σ s.final ys)
  else none

end Scan
end M0.Runtime.Reloc.Feature.Mixed
