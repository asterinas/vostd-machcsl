import M0.Runtime.Kspace.Pool.LocalInsert.Inspect
import M0.Runtime.FrameAllocator.Insertion.Install

namespace M0.Runtime.Kspace.Pool.LocalInsert.Check
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Insertion
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {lo base sp old source : PAddr} {k : Nat}

theorem compareRun (tag : t.regs.get 11 ≠ old) (label : t.regs.get 12 = old) :
    Early.run (entry+164) t compare imageBank = some (entry+288,t) :=
  Inspect.compareRun (p := entry) (xs := compare) (t := t) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) tag label

theorem storeRun (h : Ready b s lo base sp k 0 source)
    (out : Inspect.Checked s t base sp k source 0 true)
    (inc : ListId.Post t u source) :
    Early.run (entry+192) u store imageBank = some (entry+288,Inspect.installed u base k source) := by
  exact Inspect.storeRun (p := entry) (base := base) (k := k) (xs := store)
    (by kernel_rfl) (by decide +kernel) (h.table.legalAt k h.small 24)
    ⟨_,labelAfter (t := t) h out.writes⟩ (out.compared rfl).1 (out.compared rfl).2.1 inc

theorem storePost (h : Ready b s lo base sp k 0 source)
    (out : Inspect.Checked s t base sp k source 0 true)
    (inc : ListId.Post t u source) :
    Post s (Inspect.installed u base k source) base sp k 0 source true := by
  obtain ⟨keep,tag,count⟩ := Inspect.post (base := base) (k := k)
    ⟨_,labelAfter (t := t) h out.writes⟩ (h.table.counterField h.small 24) out.keeps inc
  exact ⟨keep,tag,count,_,_,out.writes,inc.writes,Writes.store _ _ _ _⟩

theorem path [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {x}, Slot.Frame b x → Claim.Dynamic cpu cfg K (Slot.va x 7) (Slot.pa b x 7))
    (h : Ready b s lo base sp k old source) :
    ∃ t, Binary.path phys K cpu cfg (entry+120) (s.own cpu) (route b lo k old)
      (entry+288) (t.own cpu) ∧ Post s t base sp k old source (issued b lo k old) := by
  obtain ⟨t,exec,out⟩ := inspectAt cpu hc bank p access dyn h
  have count := countAfter (t := t) h out.writes
  have label := labelAfter (t := t) h out.writes
  have no : Post s t base sp k old source false :=
    ⟨out.keeps,label,count,_,_,out.writes,.refl _ _ _,.refl _ _ _⟩
  unfold route issued
  cases active : reached b lo k
  · rw [active] at exec
    exact ⟨_,exec,no⟩
  rw [active] at exec out
  by_cases fresh : old = 0
  · subst old
    obtain ⟨u,inc,status⟩ := Issue.path cpu hc bank access probeLinked (s := t) count (h.safe rfl)
    have tail := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (storeRun h out status)
    exact ⟨_,exec.append (inc.append tail),storePost h out status⟩
  have diff := (out.compared rfl).2.1
  rw [idOf,ite_eq_right fresh] at diff
  have tail := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (compareRun (t := t) diff (out.compared rfl).2.2)
  simp only [Inspect.target,ite_true,ite_eq_right fresh,decide_eq_false fresh,Bool.true_and] at exec ⊢
  exact ⟨_,exec.append tail,no⟩

end M0.Runtime.Kspace.Pool.LocalInsert.Check
