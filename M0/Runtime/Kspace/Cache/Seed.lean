import M0.Runtime.Metadata.Borrow.Initial
import M0.Runtime.Kspace.Cache.Fields
import M0.Runtime.Kspace.Pool.Cells

/-! The primary hart uses its ELF CPU-local template directly. Both
borrow flags and the one-page cache count are initialized data, outside
the BSS clear. Preserve their ELF values until the respective reads. -/
namespace M0.Runtime.Kspace.Cache
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reloc Geometry Report

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

inductive Cell where
  | borrow
  | count
  | pool
  | size (i : Fin 15)

def Cell.addr : Cell → PAddr
  | .borrow => Enter.borrowPA
  | .count => Enter.countPA
  | .pool => physical KA.localPool
  | .size i => Pool.Miss.countPA (3 + i.val)

def Cell.initial (c : Cell) (img : Image) := (Globals.data img).read c.addr 8

def imageOK (img : Image) : Bool :=
  Cell.borrow.initial img == 0 && (Cell.count.initial img == 0 && (Cell.pool.initial img == 0 &&
    (List.finRange 15).all (fun i => (Cell.size i).initial img == 0)))

def Seed (img : Image) (m : Memory) : Prop :=
  ∀ c : Cell, Word m c.addr 8 (c.initial img)

namespace Seed

variable {img : Image} {m t : Memory} {b : BootConfig}

theorem borrow (h : Seed img m) (ok : imageOK img = true) :
    Word m Enter.borrowPA 8 0 := by
  have initial := h .borrow
  simp only [imageOK,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1] at initial
  exact initial

theorem count (h : Seed img m) (ok : imageOK img = true) :
    Word m Enter.countPA 8 0 := by
  have initial := h .count
  simp only [imageOK,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.2.1] at initial
  exact initial

theorem pool (h : Seed img m) (ok : imageOK img = true) :
    Word m (physical KA.localPool) 8 0 := by
  have initial := h .pool
  simp only [imageOK,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.2.2.1] at initial
  exact initial

theorem empty (h : Seed img m) (ok : imageOK img = true) : Pool.Miss.Empty m := by
  intro i lo hi
  obtain ⟨j, rfl⟩ : ∃ j : Fin 15, i = 3 + j.val := ⟨⟨i - 3, by omega⟩, by simp; omega⟩
  have initial := h (.size j)
  simp only [imageOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  rw [ok.2.2.2 j (by simp)] at initial
  exact initial

theorem simulate (h : Seed img m) (R : Simulation) (rel : R.rel m t) : Seed img t :=
  fun c => R.word rel (h c)

theorem project (h : Seed img t) (space : Space b m) (rel : View.simulation.rel m t) :
    Seed img m := by
  intro c
  have read : Has m c.addr 8 := hasInside space.data
    (by cases c <;> unfold View.Interval.inside <;> decide +kernel +revert)
  obtain ⟨x,word⟩ := read
  have eq : x = c.initial img :=
    (Prod.mk.inj (Option.some.inj ((View.simulation.word rel word).symm.trans (h c)))).1
  exact eq ▸ word

theorem probe (h : Seed img m) (keep : Feature.Preserved m t) : Seed img t :=
  fun c => keep (h c) (by cases c <;> decide +kernel +revert)

theorem selection (h : Seed img m) (keep : Processors.Preserved m t) : Seed img t :=
  fun c => keep.keep (h c) (by cases c <;> decide +kernel +revert)
    (by cases c <;> decide +kernel +revert) (by cases c <;> decide +kernel +revert)

theorem newStack {xs : Bytes} (h : Seed img (Node.Cpus.memory xs m)) (ys : Bytes) :
    Seed img (Node.Cpus.memory ys m) := by
  intro c
  have miss : (Span.mk initStackPA initStackSize (fun _ => 0)).covers c.addr 8 ≠ true := by
    cases c <;> decide +kernel +revert
  exact (cons_word (s := ⟨initStackPA,initStackSize,ys⟩) miss).mpr
    ((cons_word (s := ⟨initStackPA,initStackSize,xs⟩) miss).mp (h c))

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem atArgs (h : Suitable i.config) (st : Bytes) : Seed img (Args.memory i img st) := by
  have elf := Args.span i img (st := st) (Globals.data img) (List.mem_of_getElem? (i := 10) rfl)
  intro c
  have hit : (Span.mk Input.Tail.dataPA Input.Tail.dataSize (fun _ => 0)).covers c.addr 8 = true :=
    by cases c <;> decide +kernel +revert
  exact (View.field (Args.sep i img h st) elf hit).mpr rfl

theorem atExtension (c : Certificate img dt i.config.harts)
    (h : Suitable i.config) (ok : i.tailOK img = true)
    {s : State} (old : i.AtExtension img c.regionCount s) : Seed img s.mem := by
  obtain ⟨t,st,d,_,keep⟩ := i.extensionFrame h ok (i.mappedOfSuitable h)
    c.chosen c.ram c.tables
  have eq : s = t := (Prod.mk.inj (Option.some.inj (old.reached.symm.trans d.reached))).2
  subst s
  exact fun cell => keep (atArgs i h st cell) (by cases cell <;> decide +kernel +revert)

end Seed
end M0.Runtime.Kspace.Cache
