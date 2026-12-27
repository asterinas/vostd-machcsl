import M0.Code.Elf

/-! Extract boot resources from an FDT without assuming offsets, a
particular RAM size or a fixed list of harts. This is a specification
of the input, separate from the machine code implementing the traversal.
The supported binding has one memory tuple with two cells per field
and a single address cell for hart IDs. -/
namespace M0.Runtime
open MachCSL

structure Resources where
  ram : RamBank
  ids : List Nat
  deriving DecidableEq, Repr

namespace Fdt

abbrev Name := List Nat
def ascii (s : String) : Name := s.toList.map Char.toNat

structure Field where
  off : Nat
  len : Nat
  deriving Inhabited

structure Node where
  name : Name
  props : List (Name × Field) := []

def Node.get (n : Node) (s : String) := n.props.lookup (ascii s)
def Node.named (n : Node) (s : String) := n.name.takeWhile (· != 64) == ascii s

def be (dt : File) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 256 * be dt off n + dt.byte (off+n)

def word (dt : File) (off : Nat) := be dt off 4

def cstr (dt : File) (pos : Nat) : Nat → Option Name
  | 0 => none
  | n+1 =>
    let x := dt.byte pos
    if x == 0 then some [] else (cstr dt (pos+1) n).map (x :: ·)

def align4 (i : Nat) := ((i + 3) / 4) * 4

structure Header where
  start : Nat
  stop : Nat
  strings : Nat
  stringsEnd : Nat

def header (dt : File) : Option Header := do
  guard (dt.size ≥ 40 && word dt 0 == 0xd00dfeed && word dt 4 == dt.size)
  guard (word dt 20 == 17 && word dt 24 ≤ 17)
  let start := word dt 8
  let strings := word dt 12
  let stop := start + word dt 36
  let last := strings + word dt 32
  guard (40 ≤ start && start % 4 == 0 && stop ≤ strings && last ≤ dt.size)
  return ⟨start,stop,strings,last⟩

structure Tree where
  root : Node
  cpus : Node
  memory : Node
  children : List Node

structure PartialTree where
  root : Option Node := none
  cpus : Option Node := none
  memory : Option Node := none
  children : List Node := []

/-- Keep only the root, its memory and cpus nodes, and the direct
children of cpus. Nested interrupt controllers are not CPU nodes. -/
def close (t : PartialTree) (node : Node) (parents : List Node) : Option PartialTree := do
  match parents with
  | [] =>
    guard (node.name.isEmpty && t.root.isNone)
    return {t with root := some node}
  | [_] =>
    if node.named "cpus" then
      guard t.cpus.isNone
      return {t with cpus := some node}
    if node.named "memory" then
      guard t.memory.isNone
      return {t with memory := some node}
    return t
  | [p,_] =>
    if p.named "cpus" then return {t with children := node :: t.children}
    return t
  | _ => return t

/-- Every token consumes at least four bytes. No path length or
iteration count is taken from the concrete instruction trace. -/
def walk (dt : File) (h : Header) (pos : Nat) (stack : List Node) (t : PartialTree) :
    Nat → Option Tree
  | 0 => none
  | fuel+1 => do
    guard (pos + 4 ≤ h.stop)
    match word dt pos with
    | 1 =>
      guard t.root.isNone
      let name ← cstr dt (pos+4) (h.stop-(pos+4))
      walk dt h (align4 (pos+5+name.length)) (⟨name,[]⟩ :: stack) t fuel
    | 2 =>
      let node :: rest := stack | none
      walk dt h (pos+4) rest (← close t node rest) fuel
    | 3 =>
      let node :: rest := stack | none
      guard (pos+12 ≤ h.stop)
      let size := word dt (pos+4)
      let namePos := h.strings + word dt (pos+8)
      guard (pos+12+size ≤ h.stop && namePos < h.stringsEnd)
      let key ← cstr dt namePos (h.stringsEnd-namePos)
      guard (node.props.lookup key).isNone
      let next := {node with props := (key,⟨pos+12,size⟩) :: node.props}
      walk dt h (align4 (pos+12+size)) (next :: rest) t fuel
    | 4 => walk dt h (pos+4) stack t fuel
    | 9 =>
      guard stack.isEmpty
      return ⟨← t.root, ← t.cpus, ← t.memory, t.children.reverse⟩
    | _ => none

def parse (dt : File) : Option Tree := do
  let h ← header dt
  walk dt h h.start [] {} ((h.stop - h.start) / 4)

def cell (dt : File) (n : Node) (key : String) : Option Nat := do
  let p ← n.get key
  guard (p.len == 4)
  return word dt p.off

def stringProp (dt : File) (n : Node) (key : String) : Option Name := do
  let p ← n.get key
  cstr dt p.off p.len

/-- Status, MMU, type and reg checks for well-formed CPU nodes. -/
def hartId (dt : File) (node : Node) : Option Nat := do
  guard (node.named "cpu")
  if (node.get "status").isSome then
    let status ← stringProp dt node "status"
    guard (status == ascii "okay" || status == ascii "ok")
  let mmu ← stringProp dt node "mmu-type"
  guard (mmu != ascii "riscv,none")
  guard ((← stringProp dt node "device_type") == ascii "cpu")
  cell dt node "reg"

def resources (dt : File) (t : Tree) : Option Resources := do
  guard (cell dt t.root "#address-cells" == some 2 && cell dt t.root "#size-cells" == some 2)
  guard (cell dt t.cpus "#address-cells" == some 1 && cell dt t.cpus "#size-cells" == some 0)
  let mem ← t.memory.get "reg"
  guard (mem.len == 16)
  let bank : RamBank := ⟨be dt mem.off 8, be dt (mem.off+8) 8⟩
  return ⟨bank, t.children.filterMap (hartId dt)⟩

end Fdt

def discover (dt : File) : Option Resources := (Fdt.parse dt).bind (Fdt.resources dt)

end M0.Runtime
