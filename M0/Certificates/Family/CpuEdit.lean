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
    regSlot p ∈ editableFields src status := by
  obtain ⟨tree,parsed,atIndex⟩ := Option.bind_eq_some_iff.mp cpu
  obtain ⟨member,named⟩ := List.mem_filter.mp (List.mem_of_getElem? atIndex)
  apply List.mem_append_left
  rw [cpuFields,parsed]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨node,member,?_⟩
  rw [ite_eq_left named]
  apply List.mem_append_left
  simp [regSlots,reg]

/-- A writable 32-bit ID in a one- or two-cell CPU binding. -/
structure Slot (src : File) (index : Nat) where
  node : Fdt.Node
  field : Fdt.Field
  cpu : cpuNode src index = some node
  reg : node.get "reg" = some field
  width : RegLayout src field
  header : 40 ≤ (regSlot field).start
  inside : (regSlot field).start + 4 ≤ src.size
  packed : Edit.packed src

namespace Slot

def find (src : File) (index : Nat) : Option (Slot src index) :=
  match h : cpuNode src index with
  | none => none
  | some node =>
    match k : node.get "reg" with
    | none => none
    | some p =>
      if ok : RegLayout src p ∧ 40 ≤ (regSlot p).start ∧ (regSlot p).start + 4 ≤ src.size ∧
          src.size ≤ src.chunks.length * MachCSL.Binary.chunkSize then
        some ⟨node,p,h,k,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
      else none

variable (s : Slot src index) (id : BitVec 32)

def setId := Edit.write src (regSlot s.field).start 4 id.toNat

theorem read : Fdt.word (s.setId id) (regSlot s.field).start = id.toNat :=
  Edit.read_write s.packed _ _ _ s.inside id.isLt

theorem changed (status : Bool) :
    Agreement ⟨bank src,editableFields src status⟩ src (s.setId id) := by
  simpa only [s.width.size,setId] using
    (Agreement.refl ⟨bank src,editableFields src status⟩ src).write
      (field := regSlot s.field) (masked_reg s.cpu s.reg status) s.header id.toNat

theorem withId_eq : withId src index id = some (s.setId id) := by
  have packed := s.packed
  unfold Edit.packed at packed
  simp [withId,s.cpu,s.reg,guard,s.width,s.inside,packed,setId]

theorem readId : Fdt.regId (s.setId id) s.node = some id.toNat := by
  have valid : RegLayout (s.setId id) s.field := by
    rcases s.width with h | ⟨w,hi⟩
    · exact .inl h
    refine .inr ⟨w,Eq.trans ?_ hi⟩
    apply Edit.be_eq
    intro j hj
    exact Edit.outside _ _ _ _ _ (.inl (by simp only [regSlot,w,ite_true]; omega))
  rw [valid.read s.reg,s.read]

theorem locate (parser : parserClear (scanMask src) src = true) :
    cpuNode (s.setId id) index = some s.node := by
  rw [cpuNode,(s.changed id true).parse parser]
  exact s.cpu

theorem cell (parser : parserClear (scanMask src) src = true) :
    ((cpuNode (s.setId id) index).bind (Fdt.regId (s.setId id))) = some id.toNat := by
  rw [s.locate id parser,Option.bind_some,s.readId]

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
