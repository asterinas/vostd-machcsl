import M0.Certificates.Family.Traversal.Derive
import M0.Certificates.Family.Traversal.Fields.Spec

/-! Editing the suffix can shift the string table and change instruction
counts. Reinstantiate the checked instruction bodies against the new
file. Compare the resource boundaries and iterator positions separately,
without transporting a fixed-size execution across a changed header. -/
namespace M0.Runtime.Reloc.Family.Traversal
open MachCSL

namespace Relocation

def cursors (q : Child.Schedule) :=
  (q.parent,q.start,q.items.map fun x =>
    (x.step.parent,x.step.pos,x.step.stop,x.step.length))

def strings (dt : File) :=
  (List.range (Fdt.word dt 32)).map fun i => dt.byte (Fdt.word dt 12 + i)

def boundary (dt : File) := (Fields.afterBindings dt).map Hole.start

end Relocation
open Relocation

variable {img : Image} {src dt : File} {n m : Nat}

/-- Changing the suffix moves the strings by the change in the structure
length. Both directions use natural-number equations without truncation.
The files can have different enabled CPUs and instruction counts. -/
structure Relocation (a : Family.Traversal img src n) (b : Family.Traversal img dt m) : Prop where
  existsSuffix : (boundary src).isSome = true
  start : boundary src = boundary dt
  base : Fdt.word src 8 = Fdt.word dt 8
  names : Fdt.word src 12 + Fdt.word dt 36 = Fdt.word dt 12 + Fdt.word src 36
  size : src.size + Fdt.word dt 36 = dt.size + Fdt.word src 36
  keys : strings src = strings dt
  ram : Fields.signature src = Fields.signature dt
  steps : cursors a.route.children = cursors b.route.children

namespace Relocation
variable {a : Family.Traversal img src n} {b : Family.Traversal img dt m}

theorem symm (h : Relocation a b) : Relocation b a :=
  ⟨h.start ▸ h.existsSuffix,h.start.symm,h.base.symm,h.names.symm,h.size.symm,h.keys.symm,
    h.ram.symm,h.steps.symm⟩

def matchesLayout (a : Family.Traversal img src n) (b : Family.Traversal img dt m) :=
  (boundary src).isSome && boundary src == boundary dt &&
  Fdt.word src 8 == Fdt.word dt 8 &&
  Fdt.word src 12 + Fdt.word dt 36 == Fdt.word dt 12 + Fdt.word src 36 &&
  src.size + Fdt.word dt 36 == dt.size + Fdt.word src 36 &&
  strings src == strings dt && Fields.signature src == Fields.signature dt &&
  cursors a.route.children == cursors b.route.children

theorem check (ok : matchesLayout a b = true) : Relocation a b := by
  simp only [matchesLayout,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨part,start⟩,base⟩,names⟩,size⟩,keys⟩,ram⟩,steps⟩ := ok
  exact ⟨part,start,base,names,size,keys,ram,steps⟩

end Relocation

/-- An optional stronger result for clients following stable cursor
positions. The ordinary library can also handle changes before them. -/
def Library.relocate (lib : Library) (a : Family.Traversal img src n) (dt : File) (m : Nat) :
    Option {b : Family.Traversal img dt m // Relocation a b} := do
  let b ← lib.derive img dt m
  if ok : matchesLayout a b = true then return ⟨b,Relocation.check ok⟩
  none

end M0.Runtime.Reloc.Family.Traversal
