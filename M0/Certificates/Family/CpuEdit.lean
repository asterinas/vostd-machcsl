import M0.Certificates.Family.Processors

/-! A fixed-width edit of any CPU reg cell is independent of the
symbolic scans, including ISA probing. An ID is still subject to the
board's range, distinctness and launch checks. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {src dt : File} {index : Nat} {node : Fdt.Node} {p : Fdt.Field}

theorem Agreement.write {h : Mask} (a : Agreement h src dt) {field : Hole}
    (allowed : field ∈ h.fields) (header : 40 ≤ field.start) (v : Nat) :
    Agreement h src (Edit.write dt field.start field.size v) := by
  refine ⟨(Edit.size _ _ _ _).trans a.size,?_,?_⟩
  · intro j hj
    rw [Edit.outside _ _ _ _ _ (.inl (by omega)),a.header j hj]
  · intro j hj out
    have same := out.2 field allowed
    rw [Edit.outside _ _ _ _ _ (by unfold Hole.outside at same; omega),a.bytes j hj out]

theorem masked_reg (cpu : cpuNode src index = some node)
    (reg : node.get "reg" = some p) (status : Bool) :
    (⟨p.off,p.len⟩ : Hole) ∈ editableFields src status := by
  obtain ⟨tree,parsed,atIndex⟩ := Option.bind_eq_some_iff.mp cpu
  obtain ⟨member,named⟩ := List.mem_filter.mp (List.mem_of_getElem? atIndex)
  apply List.mem_append_left
  rw [cpuFields,parsed]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨node,member,?_⟩
  rw [ite_eq_left named]
  apply List.mem_append_left
  change (⟨p.off,p.len⟩ : Hole) ∈ ((node.get "reg").map fun q => Hole.mk q.off q.len).toList
  simp [reg]

/-- Witness a usable CPU slot once. The ID value is left symbolic. -/
structure Slot (src : File) (index : Nat) where
  node : Fdt.Node
  field : Fdt.Field
  cpu : cpuNode src index = some node
  reg : node.get "reg" = some field
  width : field.len = 4
  header : 40 ≤ field.off
  inside : field.off + 4 ≤ src.size
  packed : Edit.packed src

namespace Slot

def find (src : File) (index : Nat) : Option (Slot src index) :=
  match h : cpuNode src index with
  | none => none
  | some node =>
    match k : node.get "reg" with
    | none => none
    | some p =>
      if ok : p.len = 4 ∧ 40 ≤ p.off ∧ p.off + 4 ≤ src.size ∧
          src.size ≤ src.chunks.length * MachCSL.Binary.chunkSize then
        some ⟨node,p,h,k,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
      else none

variable (s : Slot src index) (id : BitVec 32)

def setId := Edit.write src s.field.off 4 id.toNat

theorem read : Fdt.word (s.setId id) s.field.off = id.toNat :=
  Edit.read_write s.packed _ _ _ s.inside id.isLt

theorem changed (status : Bool) :
    Agreement ⟨bank src,editableFields src status⟩ src (s.setId id) := by
  have field := masked_reg s.cpu s.reg status
  rw [s.width] at field
  exact (Agreement.refl ⟨bank src,editableFields src status⟩ src).write
    (field := ⟨s.field.off,4⟩) field s.header id.toNat

theorem withId_eq : withId src index id = some (s.setId id) := by
  rw [withId,s.cpu]
  simp only [bind,Option.bind,s.reg]
  change (do
    guard (s.field.len == 4 && s.field.off + 4 ≤ src.size &&
      src.size ≤ src.chunks.length * MachCSL.Binary.chunkSize)
    pure (Edit.write src s.field.off 4 id.toNat)) = some (s.setId id)
  have len := s.width
  have room := s.inside
  have packed := s.packed
  unfold Edit.packed at packed
  simp [guard,len,room,packed,setId]

theorem locate (parser : parserClear (scanMask src) src = true) :
    cpuNode (s.setId id) index = some s.node := by
  rw [cpuNode,(s.changed id true).parse parser]
  exact s.cpu

theorem cell (parser : parserClear (scanMask src) src = true) :
    ((cpuNode (s.setId id) index).bind fun n => Fdt.cell (s.setId id) n "reg") = some id.toNat := by
  rw [s.locate id parser,Option.bind_some,Fdt.cell,s.reg]
  simp [guard,s.width,s.read]

/-- The source proof works for every value of the reg cell. Target CPU
properties and the location of memory/reg are pure file checks. -/
def certificate {img : Image} {n : Nat} (c : Certificate img src n)
    (parser : parserClear (scanMask src) src = true)
    (cpu : metadata img (s.setId id) c.route.children n = true) :
    Reloc.Certificate img (s.setId id) n :=
  c.rebuild (s.changed id true) ((s.changed id true).offset parser) _ c.children cpu
    (c.probe_ok (s.changed id false))

end Slot
end M0.Runtime.Reloc.Family
