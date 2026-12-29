import M0.Runtime.Metadata.Borrow.Cells
import M0.Safety.Certified

/-! The first borrower receives an unlocked, empty page-table cell.
The lock, tag and unpublished bounds come from the cleared BSS. The dismiss flag is
the low byte of the CPU-local template word already checked in the ELF.
The allocator's free lists remain zero throughout the same certified run. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reloc Geometry Metadata.Borrow Report

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Metadata.Borrow.FirstCells

variable {m t : Memory} {b : BootConfig}

theorem simulate (h : FirstCells m) (R : Simulation) (rel : R.rel m t) : FirstCells t :=
  h.move fun _ word => R.word rel word

/-- To recover a word from the smaller memory view, use the coverage
in that view and uniqueness of reads in the larger memory. -/
theorem project (h : FirstCells t) (space : Space b m) (rel : View.simulation.rel m t) :
    FirstCells m := by
  apply h.move
  intro a k value cell old
  have read : Has m a k := by
    cases cell with
    | dismiss | listId => exact hasInside space.data (by unfold View.Interval.inside; decide +kernel)
    | tracking | lower => exact hasInside space.after (by unfold View.Interval.inside; decide +kernel)
    | _ => exact hasInside space.bss (by unfold View.Interval.inside; decide +kernel)
  obtain ⟨x,word⟩ := read
  have eq : x = value := (Prod.mk.inj (Option.some.inj ((View.simulation.word rel word).symm.trans old))).1
  exact eq ▸ word

theorem probe (h : FirstCells m) (keep : Feature.Preserved m t) : FirstCells t := by
  apply h.move
  intro a k value cell old
  apply keep old
  cases cell <;> decide +kernel

theorem selection (h : FirstCells m) (keep : Processors.Preserved m t) : FirstCells t := by
  apply h.move
  intro a k value cell old
  have safe : Geometry.Selection.Stable a k ∧ Log.Away a k ∧ Processors.base.toNat+104 ≤ a.toNat := by
    cases cell <;> decide +kernel
  exact keep.keep old safe.1 safe.2.1 safe.2.2

end Metadata.Borrow.FirstCells

namespace Input

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw)

private theorem firstSeed (h : Suitable i.config) (image : Globals.imageOK img = true) (st : Bytes) :
    FirstCells (Args.memory i img st) := by
  have sep := Args.sep i img h st
  have bss := Args.span i img (st := st) (Span.mk Bss.startPA Tail.beforeOnce (fun _ => 0))
    (List.mem_of_getElem? (i := 9) rfl)
  have after := Args.span i img (st := st) (Span.mk (Rust.PostFdt.oncePA+8) Tail.afterOnce (fun _ => 0))
    (List.mem_of_getElem? (i := 6) rfl)
  have elf := Args.span i img (st := st) (Globals.data img) (List.mem_of_getElem? (i := 10) rfl)
  constructor
  · rw [View.field sep bss (by decide +kernel)]
    decide +kernel
  · have hit : (Span.mk Tail.dataPA Tail.dataSize (fun _ => 0)).covers 0x8028b820 1 = true :=
      by decide +kernel
    rw [View.field sep elf hit]
    simp only [Globals.imageOK,Bool.and_eq_true,beq_iff_eq] at image
    have offset := image.1.1.1.2
    rw [show wordAt sourcePA 131 = 0x8028b820 by decide +kernel] at offset
    unfold Span.read at offset ⊢
    apply read_word
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [← nth_read (Globals.data img).bytes ((Globals.data img).offset 0x8028b820) 8 0
      (by decide),offset]
    rfl
  · rw [View.field sep bss (by decide +kernel)]
    decide +kernel
  · rw [View.field sep after (by decide +kernel)]
    decide +kernel
  · rw [View.field sep after (by decide +kernel)]
    decide +kernel
  · rw [View.field sep bss (by decide +kernel)]
    decide +kernel
  · have hit : (Span.mk Tail.dataPA Tail.dataSize (fun _ => 0)).covers listIdPA 8 = true :=
      by decide +kernel
    rw [View.field sep elf hit]
    simp only [Globals.imageOK,Bool.and_eq_true,beq_iff_eq] at image
    exact image.2

theorem firstAtExtension (c : Certificate img dt i.config.harts)
    (h : Suitable i.config) (ok : i.tailOK img = true)
    {s : State} (old : i.AtExtension img c.regionCount s) : FirstCells s.mem := by
  obtain ⟨t,st,d,_,keep⟩ := i.extensionFrame h ok (i.mappedOfSuitable h)
    c.chosen c.ram c.tables
  have eq : s = t := (Prod.mk.inj (Option.some.inj (old.reached.symm.trans d.reached))).2
  subst s
  apply (i.firstSeed h c.globals st).move
  intro a n value cell word
  apply keep word
  cases cell <;> decide +kernel

end Input
end M0.Runtime
