import M0.DeviceTree.Format.Origins
import M0.DeviceTree.Format.Payload
import M0.Certificates.Family.Checks

/-! Every hole of the actual discovery and probe masks is contained
in a property payload once the resource decoder succeeds. This discharges
the token read obligations for both masks at all depths. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

variable {doc : Document} {fill : Fill} {f : Field} {p : Hole} {t : Token}

open private M0.Runtime.Reloc.Family.payload from M0.Certificates.Family.Checks

variable {node : Node} {name : String} {status : Bool} {rs : Resources}

private theorem Sourced.payloads (s : Sourced ts node) (mem : p ∈ M0.Runtime.Reloc.Family.payload node name) :
    Payload ts p := by
  unfold M0.Runtime.Reloc.Family.payload at mem
  cases e : node.get name with
  | none => simp [e] at mem
  | some f =>
    simp [e] at mem
    subst p
    exact (s name f e).whole

private theorem Sourced.slots (s : Sourced ts node) (mem : p ∈ regSlots node) :
    Payload ts p := by
  unfold regSlots at mem
  cases e : node.get "reg" with
  | none => simp [e] at mem
  | some f =>
    simp [e] at mem
    subst p
    refine ⟨f,s "reg" f e,?_⟩
    unfold regSlot
    split <;> simp only [Within] <;> omega

theorem Valid.cpu (v : Valid dt doc fill) (mem : p ∈ cpuFields dt status) :
    Payload doc.tokens p := by
  unfold cpuFields at mem
  split at mem
  · cases mem
  rename_i tree h
  have src := v.sources h
  rcases List.mem_append.mp mem with frequency | nodes
  · exact src.cpus.payloads frequency
  obtain ⟨child,member,edit⟩ := List.mem_flatMap.mp nodes
  have node := src.children _ member
  split at edit
  · rcases List.mem_append.mp edit with reg | state
    · exact node.slots reg
    split at state
    · exact node.payloads state
    cases state
  cases edit

theorem Valid.bank (v : Valid dt doc fill) (hit : Runtime.discover dt = some rs) :
    Payload doc.tokens (Family.bank dt) := by
  obtain ⟨tree,parsed,fields⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨w,width,fields⟩ := Option.bind_eq_some_iff.mp fields
  obtain ⟨_,_,fields⟩ := Option.bind_eq_some_iff.mp fields
  obtain ⟨mem,get,fields⟩ := Option.bind_eq_some_iff.mp fields
  obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp fields
  have len : mem.len = w.length := by
    unfold guard at ok
    split at ok
    · exact beq_iff_eq.mp (by assumption)
    cases ok
  have offset : Geometry.DecodeRoute.offset dt = some mem.off := by
    simp [Geometry.DecodeRoute.offset,parsed,get]
  rw [Family.bank,offset,memoryWidths_eq parsed width,←len]
  exact ((v.sources parsed).memory "reg" mem get).whole

theorem Valid.covered (v : Valid dt doc fill) (hit : Runtime.discover dt = some rs)
    (status : Bool) : Covered doc.tokens ⟨Family.bank dt,editableFields dt status⟩ := by
  refine ⟨v.bank hit,?_⟩
  intro p mem
  rcases List.mem_append.mp mem with cpu | misc
  · exact v.cpu cpu
  exact v.payloads misc

theorem Valid.scan_visible (v : Valid dt doc fill) (hit : Runtime.discover dt = some rs) :
    doc.tokens.all (Format.visible dt (scanMask dt)) = true :=
  v.all_visible (v.covered hit true)

theorem Valid.probe_visible (v : Valid dt doc fill) (hit : Runtime.discover dt = some rs) :
    doc.tokens.all (Format.visible dt (probeMask dt)) = true :=
  v.all_visible (v.covered hit false)

end M0.Runtime.Fdt.Format
