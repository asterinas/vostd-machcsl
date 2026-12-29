import M0.Runtime.FrameAllocator.Iterator.First
import M0.Runtime.FrameAllocator.Iterator.Spill
import M0.Runtime.FrameAllocator.Iterator.Second
import M0.Runtime.FrameAllocator.Iterator.Third

/-! Compose all three selectors. An empty inner split resumes the
outer loop at the saved side. The number of outer slots strictly
decreases even when both inner slots are empty. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL M0.Early Metadata Metadata.Borrow Allocation
open Scan (Interval Side)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {n j : Nat} {s t u : State} {p : Pair} {d : Interval} {i : Option Side}
    {k : Side} {x : Option Item}

theorem Post.prepend (out : Post n j p d x t u) (edit : Edit s.mem t.mem)
    (gp : t.regs.get 3 = s.regs.get 3) : Post n j p d x s u :=
  ⟨out.row,out.gp.trans gp,edit.trans out.edit,out.args⟩

theorem Post.submit {a : Item} (args : Arguments n j p d a t)
    (edit : Edit s.mem t.mem) (gp : t.regs.get 3 = s.regs.get 3) :
    Post n j p d (some a) s t :=
  ⟨args.regs,gp,edit,fun _ eq => Option.some.inj eq ▸ args⟩

def innerEnd (found : Option Side) := if found.isSome then exitPC else firstPC

structure Checked (n j : Nat) (p : Pair) (d : Interval) (k : Side) (found : Option Side)
    (s t : State) : Prop where
  gp : t.regs.get 3 = s.regs.get 3
  edit : Edit s.mem t.mem
  empty : found = none → First n j p d (some k) t
  issued : ∀ l, found = some l → Arguments n j p d ⟨k,l⟩ t

theorem noChange (mem : t.mem = s.mem) : Edit s.mem t.mem := by rw [mem]; exact .refl _

theorem innerRun (h : Inner n j p d k i s) (space : Walk.StackSpace s.mem) :
    ∃ t, Route sites secondPC s (innerEnd ((nested p d k).poll i)) t ∧
      Checked n j p d k ((nested p d k).poll i) s t := by
  obtain ⟨u,route,out⟩ := secondRun h
  have shared := noChange out.mem
  cases eq : (nested p d k).poll i
  · rw [eq] at route
    refine ⟨u,route.grow ?_,out.gp,shared,fun _ => out.more,fun _ bad => nomatch bad⟩
    intro x hx
    simp only [sites,List.mem_append]
    grind only
  rename_i l
  rw [eq] at route
  have available : Walk.StackSpace u.mem := by rw [out.mem]; exact space
  obtain ⟨t,last,args,edit,gp⟩ := thirdRun (out.found l eq) available (polled eq)
  refine ⟨t,(route.append last).grow ?_,gp.trans out.gp,shared.trans edit,(fun bad => nomatch bad),?_⟩
  · intro x hx
    simp only [sites,List.mem_append] at hx ⊢
    grind only
  intro side hit
  cases Option.some.inj hit
  exact args

/-- Both a fresh split and a resumed callback enter the same inner
selector. The continuation is used only once both inner slots are empty. -/
theorem afterInner (h : Inner n j p d k i s) (space : Walk.StackSpace s.mem)
    (more : ∀ u, First n j p d (some k) u → Walk.StackSpace u.mem →
      ∃ t, Route sites firstPC u (dest (seek p d (some k))) t ∧
        Post n j p d (seek p d (some k)) u t) :
    let choice := (((nested p d k).poll i).map (Item.mk k)).or (seek p d (some k))
    ∃ t, Route sites secondPC s (dest choice) t ∧ Post n j p d choice s t := by
  obtain ⟨u,route,out⟩ := innerRun h space
  dsimp only
  cases pick : (nested p d k).poll i with
  | some l =>
    rw [pick] at route
    exact ⟨u,route,Post.submit (out.issued l pick) out.edit out.gp⟩
  | none =>
    rw [pick] at route
    have ready : Walk.StackSpace u.mem := fun old => out.edit.has (space old)
    obtain ⟨t,rest,final⟩ := more u (out.empty pick) ready
    exact ⟨t,route.thenRun rest,final.prepend out.edit out.gp⟩

theorem walk {i : Option Side} {s : State} (h : First n j p d i s)
    (space : Walk.StackSpace s.mem) :
    ∃ t, Route sites firstPC s (dest (seek p d i)) t ∧ Post n j p d (seek p d i) s t := by
  obtain ⟨u,route,out⟩ := firstRun h
  have shared := noChange out.mem
  cases eq : p.poll i with
  | none =>
    rw [eq] at route
    rw [miss d eq]
    refine ⟨u,route.grow ?_,out.row,out.gp,shared,fun _ bad => nomatch bad⟩
    intro x hx
    simp only [sites,List.mem_append]
    grind only
  | some side =>
    rw [eq] at route
    have atRow : Walk.StackSpace u.mem := by rw [out.mem]; exact space
    obtain ⟨v,split,inner,write,gp⟩ := highRun (out.found side eq) atRow
    have inside : Walk.StackSpace v.mem := fun old => write.has (atRow old)
    have dec := progress eq
    obtain ⟨w,scan,result⟩ := afterInner inner inside
      (fun z pos avail => walk (i := some side) (s := z) pos avail)
    have head : Route sites firstPC s secondPC v := by
      apply (route.append split).grow
      intro x hx
      simp only [sites,List.mem_append] at hx ⊢
      grind only
    rw [hit d eq]
    exact ⟨w,head.thenRun scan,result.prepend (shared.trans (.scratch write)) (gp.trans out.gp)⟩
termination_by rank i

theorem run (h : Ready n j p d s) :
    ∃ t, Route sites entry s (dest (seek p d none)) t ∧ Post n j p d (seek p d none) s t := by
  obtain ⟨u,init,firstState,mem,gp⟩ := enter h
  have available : Walk.StackSpace u.mem := by rw [mem]; exact h.space
  obtain ⟨t,route,out⟩ := walk firstState available
  refine ⟨t,(init.grow ?_).thenRun route,out.prepend (noChange mem) gp⟩
  intro x hx
  simp only [initial,sites,added,second,List.mem_append] at hx ⊢
  grind only

end M0.Runtime.FrameAllocator.Iterator
