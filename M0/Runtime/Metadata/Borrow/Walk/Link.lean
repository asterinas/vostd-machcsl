import M0.Runtime.Metadata.Borrow.Walk.Proof
import M0.Runtime.Metadata.Borrow.Entry
import M0.Runtime.Metadata.Borrow.Acquire.Spec
import M0.Runtime.Metadata.Borrow.Guard.Spec
import M0.Runtime.Metadata.Borrow.Root.Spec
import Batteries.Tactic.OpenPrivate

/-! The walker can reuse its prologue at any stack pointer whose nine
spill slots fit in the preserved boot stack. -/
namespace M0.Runtime.Metadata.Borrow.Walk
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Node (frame)
open FrameMeta (metaSP)
open Root (dfsPC)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

open private locations getLocations from M0.Runtime.Metadata.Borrow.Entry

variable {b : BootConfig} {m : Memory} {q : RegMap} {ys xs : Bytes} {x : BitVec 32}
    {s u v w t : State}

def StackSpace (mem : Memory) : Prop :=
  ∀ {a : PAddr}, (Span.mk initStackPA initStackSize (fun _ => 0)).covers a 8 = true →
    Has mem a 8

private def slots (sp : PAddr) := locations (sp + (-96)) callee

theorem readyAt {sp : PAddr} (stack : StackSpace s.mem) (ptr : s.regs.get 2 = sp)
    (level : 2 ≤ s.regs.get 11)
    (bounds : (slots sp).all (fun a => decide (legal a 8 imageBank = true ∧
      (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical a) 8 = true)) =
      true := by decide +kernel)
    (distinct : (slots sp).Pairwise disjoint := by decide +kernel) :
    Ready s := by
  have loc : (writes s.regs).map Prod.fst = slots sp := by
    rw [writes,getLocations]
    change locations (s.regs.get 2 + (-96)) callee = _
    rw [ptr]
    rfl
  refine ⟨level,?_,loc ▸ distinct⟩
  unfold CanStore
  rw [loc]
  intro a ha
  obtain ⟨ok,slot⟩ := of_decide_eq_true (List.all_eq_true.mp bounds _ ha)
  exact ⟨ok,stack slot⟩

theorem Post.stack {sp : PAddr} (post : Post s t) (space : StackSpace s.mem)
    (ptr : s.regs.get 2 = sp) :
    t.regs.get 2 = sp + (-96) ∧ StackSpace t.mem := by
  constructor
  · rw [post.regs]
    change s.regs.get 2 + (-96) = _
    rw [ptr]
  exact fun h => post.shape.has (space h)

private theorem available (d : Descriptor.Done b (frame q ys m) xs s) {a : PAddr}
    (h : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a 8 = true) :
    Has s.mem a 8 := by
  have old : Has (Descriptor.extend b (frame q ys m) xs).mem a 8 := by
    by_cases hit : (Descriptor.spanFor b xs).covers a 8 = true
    · exact ⟨_,(head_word hit).mpr rfl⟩
    exact ⟨_,(cons_word hit).mpr
      ((head_word (s := ⟨initStackPA,initStackSize,ys⟩) h).mpr rfl)⟩
  obtain ⟨_,entry,init⟩ := d.execution
  apply init.has
  rcases entry.writes with ⟨_,e⟩ | ⟨_,e⟩
  all_goals
    rw [e]
    exact (((old.put _ _ _).put _ _ _).put _ _ _).put _ _ _

theorem rootStack (d : Descriptor.Done b (frame q ys m) xs s)
    (called : Borrow.Post s u) (updated : Guard.Post x u v) (locked : Acquire.Post v w)
    (root : Root.Post w t) :
    t.regs.get 2 = metaSP + (-224) ∧ StackSpace t.mem := by
  have ptr : t.regs.get 2 = metaSP + (-224) := by
    rw [root.regs,locked.regs,updated.regs,called.regs]
    change s.regs.get 2 + (-224) = _
    rw [d.stack]
  refine ⟨ptr,?_⟩
  rw [root.mem]
  exact fun slot => locked.writes.has (updated.writes.has (called.shape.has (available d slot)))

theorem ready (d : Descriptor.Done b (frame q ys m) xs s)
    (called : Borrow.Post s u) (updated : Guard.Post x u v) (locked : Acquire.Post v w)
    (root : Root.Post w t) : Ready t := by
  obtain ⟨ptr,space⟩ := rootStack d called updated locked root
  exact readyAt space ptr (by rw [root.level]; decide)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Ready s) :
    (contract (GF := GF) cpu s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run h
  have path := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ exec
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path
  · iintro H; iexact H
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem fromRoot (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (d : Descriptor.Done b (frame q ys m) xs s)
    (called : Borrow.Post s u) (updated : Guard.Post x u v) (locked : Acquire.Post v w)
    (root : Root.Post w t) :
    path (GF := GF) cpu cfg dfsPC (t.own cpu) rows loadPC
      iprop(∃ z : State, ⌜Post t z⌝ ∗ z.own cpu) :=
  valid cpu hc bank (ready d called updated locked root)

end M0.Runtime.Metadata.Borrow.Walk
