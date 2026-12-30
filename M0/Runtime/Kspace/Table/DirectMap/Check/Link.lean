import M0.Runtime.Kspace.Table.DirectMap.Check.Inspect

/-! The selected PTE is read directly from the constructed root or
a borrowed child. Both the root and its full set of children are
returned unchanged on either branch. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Check
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Cursor (wide)
open Replenish.Cycle (Output)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s t u : State} {b : BootConfig} {a root child limit : PAddr}
    {out : Output} {d : Nat}

open Iris.BI Iris.ProofMode
open Cursor.Dfs.Root (owned)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (ram : b.ram.Within machine.ram)
include hc image access ram

theorem atLevel {l : Page} {va : PAddr} {i : Nat} {present : Bool} (h : ReadyFor s l d)
    (obj : Guard s.mem a d l va)
    (frame : Slot.Frame b a) (region : Memset.Region b.ram a 4096)
    (f : Bytes) (index : shiftedLevel l va &&& 511 = Enter.ord i) (hi : i < 512)
    (flag : Enter.selected f i &&& 1 = if present then 1 else 0) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f)
      rows (if present then presentPC else vacantPC) iprop(t.own cpu ∗ block a 4096 f) ∧
      Checked s t l i present := by
  have setupPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (setupRun h obj)
  have trace := inspectRunAt (i := i) (present := present) (located s a l d va)
    f region rfl index h.bias frame.aligned hi flag
  have path := Enter.lendPath cpu hc access ram trace
  rw [rows,sites,code,List.map_append]
  exact ⟨_,(setupPath.frame _).append path,postAt s a l va _ d i present⟩

theorem pageRunAt {va : PAddr} {i : Nat} {present : Bool} (h : Ready s limit d)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) va)
    (frame : Slot.Frame b a) (region : Memset.Region b.ram a 4096)
    (f : Bytes) (index : shiftedAt limit va &&& 511 = Enter.ord i) (hi : i < 512)
    (flag : Enter.selected f i &&& 1 = if present then 1 else 0) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f)
      rows (if present then presentPC else vacantPC) iprop(t.own cpu ∗ block a 4096 f) ∧
      PostAt s t limit i present :=
  atLevel cpu hc image access ram h.initial (.ofObject obj) frame region f index hi flag

theorem pageRun (h : Ready s limit d)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48))
    (frame : Slot.Frame b a) (region : Memset.Region b.ram a 4096)
    (f : Bytes) (flag : Enter.selected f (idx limit) &&& 1 = flagValue limit) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f)
      rows (exitPC limit) iprop(t.own cpu ∗ block a 4096 f) ∧ Post s t limit :=
  pageRunAt (present := wide limit) cpu hc image access ram h obj frame region f
    (masked limit) (idx_lt limit) flag

theorem run (h : Ready s limit d)
    (obj : Cursor.New.Return.Object s.mem (Cursor.Find.chosen root limit child)
      limit d (Stack.addr d + 48))
    (frame : Slot.Frame b (Cursor.Find.chosen root limit child))
    (lookup : Lookup b root child out limit) (real : BootImage) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ owned real root out)
      rows (exitPC limit) iprop(t.own cpu ∗ owned real root out) ∧ Post s t limit := by
  by_cases large : wide limit = true
  · simp only [Lookup,Cursor.Find.chosen,ite_eq_left large] at obj frame lookup
    obtain ⟨t,path,post⟩ := pageRun cpu hc image access ram h obj frame lookup.1 out.page
      (by rw [idx,flagValue,ite_eq_left large,ite_eq_left large]; exact lookup.2)
    refine ⟨t,?_,post⟩
    unfold owned
    apply (path.frame (Cached.assets real out.cache)).consequence
    · iintro ⟨Hs,Hpage,Hc⟩
      iframe Hs Hpage Hc
    iintro ⟨⟨Ht,Hpage⟩,Hc⟩
    iframe Ht Hpage Hc
  simp only [Lookup,Cursor.Find.chosen,ite_eq_right large] at obj frame lookup
  obtain ⟨t,path,post⟩ := pageRun cpu hc image access ram h obj frame lookup.1 (fun _ => 0)
    (by rw [Enter.selectedZero,flagValue,ite_eq_right large]; decide)
  have held := Cursor.Pages.readOnly (real := real) lookup.2 path
  refine ⟨t,?_,post⟩
  unfold owned
  apply (held.frame (block root 4096 out.page)).consequence
  · iintro ⟨Hs,Hpage,Hc⟩
    iframe Hs Hpage Hc
  iintro ⟨⟨Ht,Hc⟩,Hpage⟩
  iframe Ht Hpage Hc

theorem valid (h : Ready s limit d)
    (obj : Cursor.New.Return.Object s.mem (Cursor.Find.chosen root limit child)
      limit d (Stack.addr d + 48))
    (frame : Slot.Frame b (Cursor.Find.chosen root limit child))
    (lookup : Lookup b root child out limit) (real : BootImage) :
    (contract (GF := GF) cpu s real root limit out).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc image access ram h obj frame lookup real
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.DirectMap.Check
