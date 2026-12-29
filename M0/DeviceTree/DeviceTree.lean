import M0.DeviceTree.CellWidths

/-! Extract boot resources from an FDT without assuming offsets, a
particular RAM size or a fixed list of harts. This is a specification
of the input, separate from the machine code implementing the traversal.
The supported binding has one memory tuple with one or two cells per field
and one or two address cells for hart IDs. The IDs themselves must
fit the u32 values used by the kernel. -/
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

/-- CPU property values follow NodeProperty.as_str. Remove the trailing
NULs, including any padding in the declared length. A NUL in the middle
of the property remains part of the value. Property names still use
the first terminator in the strings block. -/
def propertyText (dt : File) (pos : Nat) : Nat → Name
  | 0 => []
  | n+1 =>
    let tail := propertyText dt (pos+1) n
    let x := dt.byte pos
    if x == 0 && tail.isEmpty then [] else x :: tail

theorem propertyText_eq {d e : File} {pos n : Nat}
    (same : ∀ j < n, d.byte (pos+j) = e.byte (pos+j)) :
    propertyText d pos n = propertyText e pos n := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    have first := same 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at first
    have tail := ih (pos := pos+1) (fun j hj => by
      rw [Nat.add_assoc]
      exact same (1+j) (by omega))
    rw [propertyText,propertyText,first,tail]

theorem propertyText_zero {dt : File} {pos n : Nat} (last : dt.byte (pos+n) = 0) :
    propertyText dt pos (n+1) = propertyText dt pos n := by
  induction n generalizing pos with
  | zero => rw [Nat.add_zero] at last; simp [propertyText,last]
  | succ n ih =>
    have tail := ih (pos := pos+1) (by rw [show pos+1+n = pos+(n+1) by omega]; exact last)
    conv => rhs; rw [propertyText]
    rw [propertyText,tail]

theorem propertyText_last {dt : File} {pos n : Nat} (last : dt.byte (pos+n) ≠ 0) :
    (propertyText dt pos (n+1)).length = n+1 := by
  induction n generalizing pos with
  | zero => rw [Nat.add_zero] at last; simp [propertyText,last]
  | succ n ih =>
    have tail := ih (pos := pos+1) (by rw [show pos+1+n = pos+(n+1) by omega]; exact last)
    have nz : (propertyText dt (pos+1) (n+1)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h
      rw [h,List.length_nil] at tail
      omega
    rw [propertyText]
    simp only [nz,Bool.and_false,Bool.false_eq_true,
      ite_false,List.length_cons,tail]

theorem propertyText_length (dt : File) (pos n : Nat) : (propertyText dt pos n).length ≤ n := by
  induction n generalizing pos with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [propertyText]
    dsimp only
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ih _)

theorem propertyText_cstr {dt : File} {pos : Nat} {s : Name}
    (h : cstr dt pos (s.length+1) = some s) :
    propertyText dt pos (s.length+1) = s := by
  induction s generalizing pos with
  | nil =>
    simp only [List.length_nil,cstr] at h
    split at h <;> simp_all [propertyText]
  | cons x xs ih =>
    rw [List.length_cons,cstr] at h
    dsimp only at h
    split at h
    · cases h
    rename_i nz
    obtain ⟨_,read,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    rw [List.length_cons,propertyText,ih read]
    simp [nz]

def stringProp (dt : File) (n : Node) (key : String) : Option Name :=
  (n.get key).map fun p => propertyText dt p.off p.len

/-- Decode the complete big-endian reg property before considering the
kernel's narrowing conversion. The layout check rejects a nonzero
upper word instead of silently truncating it. -/
def regId (dt : File) (node : Node) : Option Nat := do
  let p ← node.get "reg"
  guard (p.len == 4 || p.len == 8)
  return be dt p.off p.len

theorem regId_of_cell {dt : File} {node : Node} {id : Nat}
    (h : cell dt node "reg" = some id) : regId dt node = some id := by
  rw [cell] at h
  obtain ⟨p,field,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases size : p.len = 4
  · simpa [regId,field,guard,size,word] using h
  simp [guard,size] at h
  cases h

/-- CPU reg properties must agree with the parent bus declaration.
A disabled CPU need not have a reg property. -/
def regFits (dt : File) (cells : Option Nat) (node : Node) : Bool :=
  !node.named "cpu" || (node.get "reg").all fun p =>
    ((cells == some 1 && p.len == 4) || (cells == some 2 && p.len == 8)) &&
    (regId dt node).any fun id => decide (id < 2^32)

def cpuCells (dt : File) (xs : List Node) (cells : Option Nat) : Bool :=
  (cells == some 1 || cells == some 2) && xs.all (regFits dt cells)

/-- The ISA intersection uses every CPU with an enabled status and a
usable MMU, even if it is not selected by the later hart ID iterator. -/
def usableHart (dt : File) (node : Node) : Option Unit := do
  guard (node.named "cpu")
  if (node.get "status").isSome then
    let status ← stringProp dt node "status"
    guard (status == ascii "okay" || status == ascii "ok")
  let mmu ← stringProp dt node "mmu-type"
  guard (mmu != ascii "riscv,none")

/-- The processor count additionally requires a CPU descriptor and a
representable hart ID. The kernel skips a missing ID, but does not skip
an invalid reg length. The latter is excluded by cpuCells. -/
def hartId (dt : File) (node : Node) : Option Nat := do
  usableHart dt node
  guard ((← stringProp dt node "device_type") == ascii "cpu")
  regId dt node

theorem usable_of_id {dt : File} {node : Node} {id : Nat} (h : hartId dt node = some id) :
    usableHart dt node = some () := by
  obtain ⟨_,usable,_⟩ := Option.bind_eq_some_iff.mp h
  exact usable

theorem hartId_nonCpu (dt : File) {node : Node} (h : node.named "cpu" = false) :
    hartId dt node = none := by
  unfold hartId usableHart
  rw [h]
  rfl

/-- The linked node iterator defaults an absent root count to two
address cells or one size cell. An explicit property must still hold
one complete, supported count. -/
def widths (dt : File) (root : Node) : Option Widths := do
  let addr := if (root.get "#address-cells").isNone then some 2 else cell dt root "#address-cells"
  let size := if (root.get "#size-cells").isNone then some 1 else cell dt root "#size-cells"
  Widths.ofCounts (← addr) (← size)

/-- The default is used only to give executable observers a total width.
Successful discovery always identifies the precise counts in the file. -/
def memoryWidths (dt : File) : Widths :=
  ((parse dt).bind fun t => widths dt t.root).getD .wide

theorem memoryWidths_eq {dt : File} {tree : Tree} {w : Widths}
    (parsed : parse dt = some tree) (hw : widths dt tree.root = some w) :
    memoryWidths dt = w := by
  simp only [memoryWidths,parsed,Option.bind_some,hw,Option.getD_some]

def resources (dt : File) (t : Tree) : Option Resources := do
  let w ← widths dt t.root
  guard (cpuCells dt t.children (cell dt t.cpus "#address-cells") &&
    cell dt t.cpus "#size-cells" == some 0)
  let mem ← t.memory.get "reg"
  guard (mem.len == w.length)
  let bank : RamBank := ⟨be dt mem.off w.address.bytes, be dt (mem.off + w.address.bytes) w.size.bytes⟩
  return ⟨bank, t.children.filterMap (hartId dt)⟩

end Fdt

def discover (dt : File) : Option Resources := (Fdt.parse dt).bind (Fdt.resources dt)

end M0.Runtime
