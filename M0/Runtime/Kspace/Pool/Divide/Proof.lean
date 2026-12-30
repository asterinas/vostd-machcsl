import M0.Runtime.Kspace.Pool.Divide.Setup
import M0.Runtime.Kspace.Pool.Divide.Step

/-! Induction on the starting order gives a finite path, with either
branch of each inlined ID check. All iterations share the same
verified rows, including the original get_slot implementation. -/
namespace M0.Runtime.Kspace.Pool.Divide
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Lists (Model)
open Split (distribute_done Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s u t : State} {a sp : PAddr} {req k : Nat} {model : Model}

theorem Post.prepend (h : Post b u t a sp req k model base cap) (same : Keeps s u)
    (edit : Effect b a sp req k s.mem u.mem base) : Post b s t a sp req k model base cap := by
  refine ⟨h.toLoop,fun j ok => (h.keeps j ok).trans (same j ok),
    edit.toShape.trans h.effect.toShape,?_⟩
  intro q len x w stack rank counter headers desc
  exact h.effect.keep (edit.keep w stack rank counter headers desc) stack rank counter headers desc

theorem Post.step (le : req ≤ k)
    (h : Post b u t a sp req k (Round.update model a k) base cap) (same : Keeps s u)
    (edit : Effect b a sp k (k+1) s.mem u.mem base) : Post b s t a sp req (k+1) model base cap := by
  refine ⟨?_,fun j ok => (h.keeps j ok).trans (same j ok),edit.toShape.trans h.effect.toShape,?_⟩
  · rw [distribute,ite_eq_left le]
    exact h.toLoop
  intro q len x w stack rank counter headers desc
  have first := edit.keep w stack rank counter
    (fun j lo hi => headers j (Nat.le_trans le lo) hi)
    (fun j lo hi => desc j (Nat.le_trans le lo) hi)
  exact h.effect.keep first stack rank counter
    (fun j lo hi => headers j lo (Nat.lt_succ_of_lt hi))
    (fun j lo hi => desc j lo (Nat.lt_succ_of_lt hi))

variable (src : Target) [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {x}, Slot.Frame b x → ∀ j, j < 8 →
      Claim.Dynamic cpu cfg K (Slot.va x j) (Slot.pa b x j))
include hc bank p access dyn

theorem rounds (h : Loop b s a sp req k model base cap) (lt : req < k) :
    ∃ t, Binary.path phys K cpu cfg (loopPC src) (s.own cpu) (roundRows src) (exitPC src) (t.own cpu) ∧
      Post b s t a sp req k model base cap := by
  induction k generalizing s model with
  | zero => omega
  | succ i ih =>
    have le := Nat.le_of_lt_succ lt
    obtain ⟨u,exec,loop,same,edit⟩ := Round.run src cpu hc bank p access dyn h le
    by_cases eq : req = i
    · subst i
      rw [Attach.target,ite_eq_left rfl] at exec
      refine ⟨_,exec,?_,same,edit⟩
      rw [distribute,ite_eq_left (Nat.le_refl _),distribute_done]
      exact loop
    rw [Attach.target,ite_eq_right eq] at exec
    obtain ⟨t,tail,post⟩ := ih loop (Nat.lt_of_le_of_ne le eq)
    refine ⟨_,Replay.Program.embedTransition (exec.append tail) ?_,post.step le same edit⟩
    intro row hit
    exact (List.mem_append.mp hit).elim id id

theorem runAt (h : Ready b s a sp req k model base cap) :
    ∃ t, Binary.path phys K cpu cfg (entry src) (s.own cpu) (rows src) (exitPC src) (t.own cpu) ∧
      Post b s t a sp req k model base cap := by
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (setupRun src h)
  obtain ⟨loop,same,edit⟩ := setupPost src p h
  obtain ⟨t,tail,post⟩ := rounds src cpu hc bank p access dyn loop h.smaller
  exact ⟨_,first.append tail,post.prepend same edit⟩

end M0.Runtime.Kspace.Pool.Divide
