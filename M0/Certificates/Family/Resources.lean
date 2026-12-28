import M0.Certificates.Family.BankBytes
import M0.Certificates.Family.Parser

/-! A canonical member of a template family, obtained by replacing
both 64-bit fields of the single RAM tuple. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def withBank (src : File) (ram : RamBank) : File :=
  let pos := (bank src).start
  Edit.write (Edit.write src pos 8 ram.base) (pos+8) 8 ram.size

section
variable {src : File}

theorem layout_withBank (header : 40 ≤ (bank src).start) (bound : finish src ≤ src.size)
    (ram : RamBank) : Layout src (withBank src ram) := by
  refine ⟨header,bound,by simp only [withBank,Edit.size],?_⟩
  intro j _ out
  have clear : j < (bank src).start ∨ (bank src).start + 16 ≤ j := by
    change j + 1 ≤ (bank src).start ∨ (bank src).start + 16 ≤ j at out
    omega
  rw [withBank,Edit.outside _ _ _ _ _ (by omega),Edit.outside _ _ _ _ _ (by omega)]

theorem read_bank (packed : Edit.packed src) (bound : finish src ≤ src.size)
    {ram : RamBank} (base : ram.base < 2^64) (size : ram.size < 2^64) :
    Fdt.be (withBank src ram) (bank src).start 8 = ram.base ∧
      Fdt.be (withBank src ram) ((bank src).start+8) 8 = ram.size := by
  change (bank src).start + 16 ≤ src.size at bound
  unfold withBank
  dsimp only
  constructor
  · rw [Edit.be_eq (e := Edit.write src (bank src).start 8 ram.base)
      (fun j hj => Edit.outside _ _ _ _ _ (by omega))]
    exact Edit.read_write packed _ _ _ (by omega) base
  · exact Edit.read_write (Edit.packed_write packed _ _ _) _ _ _ (by rw [Edit.size]; omega) size

end

/-! The independent resource decoder returns the same ordered hart IDs
and both newly encoded RAM values. No execution certificate is needed
to prove this input property. -/

def cellOutside (src : File) (node : Fdt.Node) (key : String) : Bool :=
  match node.get key with
  | none => true
  | some p => decide ((bank src).outside p.off 4)

def stringOutside (src : File) (node : Fdt.Node) (key : String) : Bool :=
  match node.get key with
  | none => true
  | some p => decide ((bank src).outside p.off p.len)

def hartFields (src : File) (node : Fdt.Node) : Bool :=
  stringOutside src node "status" && stringOutside src node "mmu-type" &&
    stringOutside src node "device_type" && cellOutside src node "reg"

def fields (src : File) (t : Fdt.Tree) : Bool :=
  cellOutside src t.root "#address-cells" && cellOutside src t.root "#size-cells" &&
  cellOutside src t.cpus "#address-cells" && cellOutside src t.cpus "#size-cells" &&
  t.children.all (hartFields src)

def resourceLayout (src : File) := (Fdt.parse src).any (fields src)

variable {src dt : File}
namespace Layout
variable (a : Layout src dt)
include a

theorem cell {node : Fdt.Node} {key : String} (ok : cellOutside src node key = true) :
    Fdt.cell dt node key = Fdt.cell src node key := by
  unfold cellOutside at ok
  rw [Fdt.cell,Fdt.cell]
  cases eq : node.get key with
  | none => rfl
  | some p =>
    rw [eq] at ok
    simp only [bind,Option.bind,a.word p.off (of_decide_eq_true ok)]

theorem range {pos n : Nat} (out : (bank src).outside pos n) :
    Fdt.cstr dt pos n = Fdt.cstr src pos n := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    rw [Fdt.cstr,Fdt.cstr,a.byte pos (by unfold Hole.outside at *; omega),
      ih (by unfold Hole.outside at *; omega)]

theorem stringProp {node : Fdt.Node} {key : String} (ok : stringOutside src node key = true) :
    Fdt.stringProp dt node key = Fdt.stringProp src node key := by
  unfold stringOutside at ok
  rw [Fdt.stringProp,Fdt.stringProp]
  cases eq : node.get key with
  | none => rfl
  | some p =>
    rw [eq] at ok
    exact a.range (of_decide_eq_true ok)

theorem ids (xs : List Fdt.Node) (ok : xs.all (hartFields src) = true) :
    xs.filterMap (Fdt.hartId dt) = xs.filterMap (Fdt.hartId src) := by
  induction xs with
  | nil => rfl
  | cons node xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have head : Fdt.hartId dt node = Fdt.hartId src node := by
      have h := ok.1
      simp only [hartFields,Bool.and_eq_true] at h
      simp only [Fdt.hartId,a.stringProp h.1.1.1,a.stringProp h.1.1.2,a.stringProp h.1.2,a.cell h.2]
    rw [List.filterMap_cons,List.filterMap_cons,head,ih ok.2]

theorem resources {r : Resources} (parser : parserLayout src = true)
    (checks : resourceLayout src = true) (old : Runtime.discover src = some r) :
    Runtime.discover dt = some ⟨⟨Fdt.be dt (bank src).start 8,
      Fdt.be dt ((bank src).start+8) 8⟩,r.ids⟩ := by
  obtain ⟨t,parse,found⟩ := Option.bind_eq_some_iff.mp old
  rw [resourceLayout,parse] at checks
  change fields src t = true at checks
  simp only [fields,Bool.and_eq_true] at checks
  rw [Runtime.discover,a.parse parser,parse,Option.bind_some,Fdt.resources,
    a.cell checks.1.1.1.1,a.cell checks.1.1.1.2,a.cell checks.1.1.2,a.cell checks.1.2,a.ids _ checks.2]
  obtain ⟨u,root,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v,cpus,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨mem,field,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨w,len,found⟩ := Option.bind_eq_some_iff.mp found
  have index : (bank src).start = mem.off := by
    simp only [bank,Geometry.DecodeRoute.offset,parse,field,bind,Option.bind]
    rfl
  cases found
  exact Option.bind_eq_some_iff.mpr ⟨u,root,Option.bind_eq_some_iff.mpr
    ⟨v,cpus,Option.bind_eq_some_iff.mpr ⟨mem,field,Option.bind_eq_some_iff.mpr
      ⟨w,len,by rw [index]; rfl⟩⟩⟩⟩

end Layout

theorem discover_withBank (header : 40 ≤ (bank src).start) (bound : finish src ≤ src.size)
    (packed : Edit.packed src) (parser : parserLayout src = true) (checks : resourceLayout src = true)
    {r : Resources} (old : Runtime.discover src = some r)
    {ram : RamBank} (base : ram.base < 2^64) (size : ram.size < 2^64) :
    Runtime.discover (withBank src ram) = some ⟨ram,r.ids⟩ := by
  have decode := read_bank packed bound base size
  rw [(layout_withBank header bound ram).resources parser checks old,decode.1,decode.2]

end M0.Runtime.Reloc.Family
