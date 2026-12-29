import M0.Certificates.Family

/-! Batch edits to a template. Field positions are checked on the original
file. Neither the number of assignments nor their values are fixed. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

/-- Four bytes that no checked scan or ISA probe depends on. -/
structure WordField (src : File) where
  off : Nat
  header : 40 ≤ off
  bound : off + 4 ≤ src.size
  allowed : ∀ status, (⟨off,4⟩ : Hole) ∈ editableFields src status

variable {src : File} {index : Nat}

def Slot.regField (s : Slot src index) : WordField src :=
  ⟨(regSlot s.field).start,s.header,s.inside,fun status => by
    rw [← s.width.size]
    exact masked_reg s.cpu s.reg status⟩

def timebaseField (src : File) : Option (WordField src) := do
  let t ← Fdt.parse src
  let p ← t.cpus.get "timebase-frequency"
  if ok : p.len = 4 ∧ 40 ≤ p.off ∧ p.off + 4 ≤ src.size ∧
      (⟨p.off,4⟩ : Hole) ∈ editableFields src true ∧ (⟨p.off,4⟩ : Hole) ∈ editableFields src false then
    some ⟨p.off,ok.2.1,ok.2.2.1,fun status => by
      cases status
      · exact ok.2.2.2.2
      · exact ok.2.2.2.1⟩
  else none

abbrev Setting (src : File) := WordField src × BitVec 32

namespace Setting

/-- Assignments near the head take precedence. Use Disjoint to read
every field back independently, including the two words of the RAM tuple. -/
def applyAll (ram : RamBank) : List (Setting src) → File
  | [] => withBank src ram
  | (f,v)::xs => Edit.write (applyAll ram xs) f.off 4 v.toNat

abbrev Disjoint (xs : List (Setting src)) : Prop :=
  (∀ x ∈ xs, (bank src).outside x.1.off 4) ∧
    xs.Pairwise (fun x y => x.1.off + 4 ≤ y.1.off ∨ y.1.off + 4 ≤ x.1.off)

variable (ram : RamBank) (xs : List (Setting src))

theorem size : (applyAll ram xs).size = src.size := by
  induction xs with
  | nil => simp only [applyAll,withBank,Edit.size]
  | cons x xs ih => rw [applyAll,Edit.size,ih]

theorem packed (hp : Edit.packed src) : Edit.packed (applyAll ram xs) := by
  induction xs with
  | nil => exact Edit.packed_write (Edit.packed_write hp _ _ _) _ _ _
  | cons x xs ih => exact Edit.packed_write ih _ _ _

theorem agreement (header : 40 ≤ (bank src).start) (bound : finish src ≤ src.size)
    (status : Bool) :
    Agreement ⟨bank src,editableFields src status⟩ src (applyAll ram xs) := by
  induction xs with
  | nil => exact (layout_withBank header bound ram).agreement _
  | cons x xs ih =>
    exact ih.write (field := ⟨x.1.off,4⟩) (x.1.allowed status) x.1.header x.2.toNat

theorem read (hp : Edit.packed src) (ok : Disjoint xs) (x : Setting src) (mem : x ∈ xs) :
    Fdt.word (applyAll ram xs) x.1.off = x.2.toNat := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨outside,pairs⟩ := ok
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pairs
    rw [applyAll]
    rcases List.mem_cons.mp mem with rfl | member
    · exact Edit.read_write (packed ram ys hp) _ _ _ (by rw [size]; exact x.1.bound) x.2.isLt
    · refine Eq.trans ?_ (ih ⟨fun a ha => outside a (List.mem_cons_of_mem _ ha),tail⟩ member)
      apply Edit.be_eq
      intro j hj
      have := head x member
      exact Edit.outside _ _ _ _ _ (by omega)

theorem readBank (hp : Edit.packed src) (bound : finish src ≤ src.size) (ok : Disjoint xs)
    (base : ram.base < 256^(Fdt.memoryWidths src).address.bytes)
    (capacity : ram.size < 256^(Fdt.memoryWidths src).size.bytes) :
    Fdt.be (applyAll ram xs) (bank src).start (Fdt.memoryWidths src).address.bytes = ram.base ∧
      Fdt.be (applyAll ram xs) ((bank src).start + (Fdt.memoryWidths src).address.bytes)
        (Fdt.memoryWidths src).size.bytes = ram.size := by
  induction xs with
  | nil => exact read_bank hp bound base capacity
  | cons y ys ih =>
    obtain ⟨out,pairs⟩ := ok
    have clear := out y (.head _)
    obtain ⟨a,b⟩ := ih ⟨fun x h => out x (List.mem_cons_of_mem _ h),
      (List.pairwise_cons.mp pairs).2⟩
    rw [applyAll]
    have same := sameBankBytes (src := applyAll ram ys)
      (dt := Edit.write (applyAll ram ys) y.1.off 4 y.2.toNat)
      (pos := (bank src).start) (Fdt.memoryWidths src) (fun j hj => by
        apply Edit.outside
        change y.1.off + 4 ≤ (bank src).start ∨ (bank src).start + (Fdt.memoryWidths src).length ≤ y.1.off at clear
        omega)
    exact ⟨same.1.trans a,same.2.trans b⟩

end Setting

namespace Template
variable {img : Image} {n : Nat} {masks : Feature.Masks} (c : Template img src n masks)
    (ram : RamBank) (xs : List (Setting src))

include c in
theorem parseSettings (parser : parserClear (scanMask src) src = true) :
    Fdt.parse (Setting.applyAll ram xs) = Fdt.parse src :=
  (Setting.agreement ram xs c.checks.header c.checks.within true).parse parser

/-- Reuse both sets of traces for any batch. Only a pure metadata check
remains here. The usual launch constraints apply to the resulting DTB. -/
def forSettings (parser : parserClear (scanMask src) src = true)
    (cpu : metadata img (Setting.applyAll ram xs) c.cert.route.children n = true) :
    Reloc.Certificate img (Setting.applyAll ram xs) n :=
  let scans := Setting.agreement ram xs c.checks.header c.checks.within true
  c.cert.rebuild scans (scans.offset parser) _ c.cert.children cpu
    (c.cert.probe_ok (Setting.agreement ram xs c.checks.header c.checks.within false))

end Template
end M0.Runtime.Reloc.Family
