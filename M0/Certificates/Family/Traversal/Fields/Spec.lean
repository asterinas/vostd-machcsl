import M0.Certificates.Family.Traversal
import M0.Certificates.Family.Transfer
import M0.Certificates.Family.Queries.Segments.Link

/-! Prove a traversal without reading selected extra fields, such as the
ISA strings. The selection affects only memory discovery and processor
enumeration. The target still needs its own ISA and boot query proofs. -/
namespace M0.Runtime.Reloc.Family.Traversal.Fields
open MachCSL M0.Early M0.Mapped Allocation Allocation.Processors Node.Cpus
open Family.Queries

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-- These offsets are suggestions. Any load touching them rejects the
guarded machine execution, even on malformed or overlapping fields. -/
def isa (dt : File) : List Hole :=
  match Fdt.parse dt with
  | none => []
  | some tree =>
    tree.children.flatMap fun node =>
      if node.named "cpu" then
        ["riscv,isa", "riscv,isa-extensions", "riscv,isa-base"].filterMap fun key =>
          (node.get key).map fun p => ⟨p.off,p.len⟩
      else []

/-- Propose the rest of the structure block after both the memory and
CPU subtrees. A source checked with this guard can tolerate changed
tokens and subtrees here, including insertion or removal of /chosen.
The target header must still agree and its own queries must succeed. -/
def afterBindings (dt : File) : Option Hole := do
  let h ← Fdt.header dt
  let t ← Fdt.parse dt
  -- The parser records each node's properties in reverse file order.
  let (_,cpu) ← t.cpus.props.head?
  let (_,ram) ← t.memory.props.head?
  let pos := Fdt.align4 (max (cpu.off + cpu.len) (ram.off + ram.len))
  let start ← Queries.skip dt h.stop pos 1 ((h.stop - pos) / 4)
  guard (start < h.stop)
  return ⟨start,h.stop - start⟩

def suggested (dt : File) := isa dt ++ (afterBindings dt).toList

def mask (src : File) (fields : List Hole) : Mask :=
  {scanMask src with fields := fields ++ (scanMask src).fields}

/-- The target guard can omit holes. It cannot newly hide a load
whose independence was not checked at the source. -/
def holes (m : Mask) := m.ram :: m.fields

def covers (outer inner : Hole) : Bool :=
  decide (outer.start ≤ inner.start ∧ inner.start + inner.size ≤ outer.start + outer.size)

/-- Compare offsets and cell counts as data, avoiding reduction of
dependent equality proofs for two complete FDT parses. -/
def signature (dt : File) :=
  let p := bankSignature dt
  (p.1,p.2.address.count,p.2.size.count)

def accepts (src dt : File) (fields : List Hole) : Bool :=
  agrees (mask src fields) src dt &&
  (holes (scanMask dt)).all (fun h => (holes (mask src fields)).any (fun p => covers p h)) &&
  signature dt == signature src

section
variable (img : Image) (src : File) (fields : List Hole)

def memory (n : Nat) : Bool :=
  letI : Stack.Window := .deep
  let rules := Segments.names src (Discover.data img src) (mask := mask src fields)
  match Segments.run rules n KA.fdtMemory Discover.start n with
  | none => false
  | some (pc,t) => pc == Geometry.DecodeStart.pc && decide (Discover.Answer src t)

def processors (r : Child.Route) : Bool :=
  let rules := Segments.names src (Enter.data src (roBytes img)) (mask := mask src fields)
  match Segments.run rules r.lookupBlocks KA.cpus Enter.initial r.lookupBlocks with
  | none => false
  | some (pc,t) => pc == Buffer.startPC &&
      decide (Enter.Answer src r.children.parent r.children.start t)

def step (f : Child.Frame) (s : Child.Step) : Bool :=
  let rules := Segments.names src (raw src (roBytes img) (Child.writable f)) (mask := mask src fields)
  match Segments.run rules s.blocks KA.fdtChild (Child.start f s src) s.blocks with
  | none => false
  | some (pc,t) => pc == f.ret && decide (Child.Answer f s src t)

def children : List Child.Item → Bool → Bool
  | [], _ => true
  | x :: xs, first =>
    step img src fields (Child.counting first) x.step && children xs false

structure Cache where
  blocks : Nat
  route : Child.Route
  ram : memory img src fields blocks = true
  entry : processors img src fields route = true
  walk : children img src fields route.children.items true = true

end
end M0.Runtime.Reloc.Family.Traversal.Fields
