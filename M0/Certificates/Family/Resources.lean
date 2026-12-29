import M0.Certificates.Family.BankBytes
import M0.Certificates.Family.Parser

/-! A canonical member of a template family, obtained by replacing
both declared fields of the single RAM tuple. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def withBank (src : File) (ram : RamBank) : File :=
  let pos := (bank src).start
  let w := Fdt.memoryWidths src
  Edit.write (Edit.write src pos w.address.bytes ram.base)
    (pos + w.address.bytes) w.size.bytes ram.size

section
variable {src : File}

theorem layout_withBank (header : 40 ≤ (bank src).start) (bound : finish src ≤ src.size)
    (ram : RamBank) : Layout src (withBank src ram) := by
  refine ⟨header,bound,by simp only [withBank,Edit.size],?_⟩
  intro j _ out
  change j + 1 ≤ (bank src).start ∨
    (bank src).start + ((Fdt.memoryWidths src).address.bytes + (Fdt.memoryWidths src).size.bytes) ≤ j at out
  rw [withBank,Edit.outside _ _ _ _ _ (by omega),Edit.outside _ _ _ _ _ (by omega)]

theorem read_bank (packed : Edit.packed src) (bound : finish src ≤ src.size)
    {ram : RamBank} (base : ram.base < 256^(Fdt.memoryWidths src).address.bytes)
    (size : ram.size < 256^(Fdt.memoryWidths src).size.bytes) :
    Fdt.be (withBank src ram) (bank src).start (Fdt.memoryWidths src).address.bytes = ram.base ∧
      Fdt.be (withBank src ram) ((bank src).start + (Fdt.memoryWidths src).address.bytes)
        (Fdt.memoryWidths src).size.bytes = ram.size := by
  change (bank src).start + ((Fdt.memoryWidths src).address.bytes + (Fdt.memoryWidths src).size.bytes) ≤ src.size at bound
  unfold withBank
  dsimp only
  constructor
  · rw [Edit.be_eq (e := Edit.write src (bank src).start (Fdt.memoryWidths src).address.bytes ram.base)
      (fun j hj => Edit.outside _ _ _ _ _ (by omega))]
    exact Edit.read_write packed _ _ _ (by omega) base
  · exact Edit.read_write (Edit.packed_write packed _ _ _) _ _ _ (by rw [Edit.size]; omega) size

end

/-! The independent resource decoder returns the same ordered hart IDs
and both newly encoded RAM values. No execution certificate is needed
to prove this input property. -/

/-- Both component reads are preserved by equality of the bytes of a
single tuple, including when the components differ in width. -/
theorem sameBankBytes {src dt : File} {pos : Nat} (w : Fdt.Widths)
    (same : ∀ j < w.length, dt.byte (pos+j) = src.byte (pos+j)) :
    Fdt.be dt pos w.address.bytes = Fdt.be src pos w.address.bytes ∧
    Fdt.be dt (pos + w.address.bytes) w.size.bytes = Fdt.be src (pos + w.address.bytes) w.size.bytes := by
  unfold Fdt.Widths.length at same
  constructor
  · exact Edit.be_eq (fun j hj => same j (by omega))
  · exact Edit.be_eq (fun j hj => by rw [Nat.add_assoc]; exact same _ (by omega))

def Mask.hartFields (mask : Mask) (node : Fdt.Node) : Bool :=
  mask.fixed node "status" && mask.fixed node "mmu-type" &&
    mask.fixed node "device_type" && mask.fixed node "reg"

def fields (src : File) (t : Fdt.Tree) : Bool :=
  let mask : Mask := ⟨bank src,[]⟩
  mask.fixed t.cpus "#address-cells" && mask.fixed t.cpus "#size-cells" &&
  t.children.all mask.hartFields

def resourceLayout (src : File) := (Fdt.parse src).any (fields src)

/-- A change outside all relevant CPU properties preserves both the
ordered IDs and the parent width check, including upper cells. -/
def SameHarts (src dt : File) (xs : List Fdt.Node) : Prop :=
  (∀ cells, Fdt.cpuCells dt xs cells = Fdt.cpuCells src xs cells) ∧
  xs.filterMap (Fdt.hartId dt) = xs.filterMap (Fdt.hartId src)

theorem sameCpuCells {src dt : File} {xs : List Fdt.Node}
    (reg : ∀ n ∈ xs, n.named "cpu" = true → Fdt.regId dt n = Fdt.regId src n)
    (cells : Option Nat) : Fdt.cpuCells dt xs cells = Fdt.cpuCells src xs cells := by
  have fits (n : Fdt.Node) (hn : n ∈ xs) :
      Fdt.regFits dt cells n = Fdt.regFits src cells n := by
    by_cases cpu : n.named "cpu" = true
    · simp only [Fdt.regFits,reg n hn cpu]
    simp [Fdt.regFits,cpu]
  have checks : xs.all (Fdt.regFits dt cells) = xs.all (Fdt.regFits src cells) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h n hn => (fits n hn).symm.trans (h _ hn),
      fun h n hn => (fits n hn).trans (h _ hn)⟩
  rw [Fdt.cpuCells,Fdt.cpuCells,checks]

theorem sameHarts {src dt : File} {xs : List Fdt.Node}
    (fixed : ∀ n ∈ xs,
      Fdt.stringProp dt n "status" = Fdt.stringProp src n "status" ∧
      Fdt.stringProp dt n "mmu-type" = Fdt.stringProp src n "mmu-type" ∧
      Fdt.stringProp dt n "device_type" = Fdt.stringProp src n "device_type" ∧
      ∀ p, n.get "reg" = some p → ∀ j < p.len, dt.byte (p.off+j) = src.byte (p.off+j)) :
    SameHarts src dt xs := by
  have reg (n : Fdt.Node) (hn : n ∈ xs) : Fdt.regId dt n = Fdt.regId src n := by
    rw [Fdt.regId,Fdt.regId]
    cases eq : n.get "reg" with
    | none => rfl
    | some p => simp only [bind,Option.bind,Edit.be_eq ((fixed n hn).2.2.2 p eq)]
  constructor
  · exact sameCpuCells (fun n hn _ => reg n hn)
  · induction xs with
    | nil => rfl
    | cons n xs ih =>
      obtain ⟨s,m,t,_⟩ := fixed n List.mem_cons_self
      have head : Fdt.hartId dt n = Fdt.hartId src n := by
        simp only [Fdt.hartId,Fdt.usableHart,s,m,t,reg n List.mem_cons_self]
      rw [List.filterMap_cons,List.filterMap_cons,head,
        ih (fun x hx => fixed x (List.mem_cons_of_mem _ hx))
          (fun x hx => reg x (List.mem_cons_of_mem _ hx))]

variable {src dt : File}
namespace Agreement
variable {mask : Mask} (a : Agreement mask src dt)
include a

theorem stringProp {node : Fdt.Node} {key : String} (ok : mask.fixed node key = true) :
    Fdt.stringProp dt node key = Fdt.stringProp src node key := by
  unfold Mask.fixed at ok
  rw [Fdt.stringProp,Fdt.stringProp]
  cases eq : node.get key with
  | none => rfl
  | some p =>
    rw [eq] at ok
    have out : mask.outside p.off p.len := of_decide_eq_true ok
    simp only [Option.map_some]
    congr 1
    exact Fdt.propertyText_eq (fun j hj => a.byte _ (Mask.part out (by omega) (by omega)))

theorem harts (xs : List Fdt.Node) (ok : xs.all mask.hartFields = true) :
    SameHarts src dt xs := by
  apply sameHarts
  intro n hn
  have h := List.all_eq_true.mp ok n hn
  simp only [Mask.hartFields,Bool.and_eq_true] at h
  refine ⟨a.stringProp h.1.1.1,a.stringProp h.1.1.2,a.stringProp h.1.2,?_⟩
  intro p eq j hj
  have outside := h.2
  rw [Mask.fixed,eq] at outside
  exact a.byte _ (Mask.sub (of_decide_eq_true outside) hj)

end Agreement

namespace Layout
variable (a : Layout src dt)
include a

theorem resources {r : Resources} (parser : parserLayout src = true)
    (checks : resourceLayout src = true) (old : Runtime.discover src = some r) :
    Runtime.discover dt = some ⟨⟨Fdt.be dt (bank src).start (Fdt.memoryWidths src).address.bytes,
      Fdt.be dt ((bank src).start + (Fdt.memoryWidths src).address.bytes)
        (Fdt.memoryWidths src).size.bytes⟩,r.ids⟩ := by
  obtain ⟨t,parse,found⟩ := Option.bind_eq_some_iff.mp old
  rw [resourceLayout,parse] at checks
  change fields src t = true at checks
  simp only [fields,Bool.and_eq_true] at checks
  have fixed := a.agreement []
  rw [Runtime.discover,a.parse parser,parse,Option.bind_some,Fdt.resources,
    fixed.widths parser parse,fixed.cell checks.1.1,fixed.cell checks.1.2,
    (fixed.harts _ checks.2).1,(fixed.harts _ checks.2).2]
  obtain ⟨u,root,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v,cpus,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨mem,field,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨w,len,found⟩ := Option.bind_eq_some_iff.mp found
  have index : (bank src).start = mem.off := by
    simp only [bank,Geometry.DecodeRoute.offset,parse,field,bind,Option.bind]
    rfl
  cases found
  rw [Fdt.memoryWidths_eq parse root]
  exact Option.bind_eq_some_iff.mpr ⟨u,root,Option.bind_eq_some_iff.mpr
    ⟨v,cpus,Option.bind_eq_some_iff.mpr ⟨mem,field,Option.bind_eq_some_iff.mpr
      ⟨w,len,by rw [index]; rfl⟩⟩⟩⟩

end Layout

theorem discover_withBank (header : 40 ≤ (bank src).start) (bound : finish src ≤ src.size)
    (packed : Edit.packed src) (parser : parserLayout src = true) (checks : resourceLayout src = true)
    {r : Resources} (old : Runtime.discover src = some r)
    {ram : RamBank} (base : ram.base < 256^(Fdt.memoryWidths src).address.bytes)
    (size : ram.size < 256^(Fdt.memoryWidths src).size.bytes) :
    Runtime.discover (withBank src ram) = some ⟨ram,r.ids⟩ := by
  have decode := read_bank packed bound base size
  rw [(layout_withBank header bound ram).resources parser checks old,decode.1,decode.2]

end M0.Runtime.Reloc.Family
