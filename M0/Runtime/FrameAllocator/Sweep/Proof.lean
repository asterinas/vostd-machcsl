import M0.Runtime.FrameAllocator.Sweep.Spec
import M0.Runtime.FrameAllocator.Schedule.Order
import M0.Runtime.FrameAllocator.Submit.Handle

/-! A table step consumes at least one array record, including when
a region is wholly excluded and yields no allocator callback. The
same restart instruction is used after a callback finishes its row. -/
namespace M0.Runtime.FrameAllocator.Sweep
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize
open Scan (Interval)
open Schedule (Job pair pending)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {n i j : Nat} {s t u : State} {pick : Option Job} {lo hi : Interval}
    {rs : List Region} {a : Arena} {low high : PAddr}

theorem Post.prepend (post : Post n lo hi pick t u) (edit : Edit s.mem t.mem)
    (gp : t.regs.get 3 = s.regs.get 3) : Post n lo hi pick s u :=
  ⟨post.regs,edit.trans post.edit,post.gp.trans gp,post.args⟩

theorem Post.chosen {r : Region} {x : Iterator.Item}
    (post : Iterator.Post n i (pair lo r) hi (some x) s t) :
    Post n lo hi (some ⟨i,r,x⟩) s t :=
  ⟨post.row.toRegisters,post.edit,post.gp,fun _ eq => Option.some.inj eq ▸ post.args x rfl⟩

theorem restart (input : Inputs rs a low high s.mem) (row : AtRow s.regs rs.length i)
    (lt : i < rs.length) :
    ∃ t, Route sites Start.resumePC s entry t ∧ Find.Ready rs (i+1) t ∧
      t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨⟨sp,limit,base,third,second,first,usable,two,empty,level⟩,ptr⟩ := row
  exact ⟨_,(Route.exactRun (Start.resumeRun (s := s) ptr)).left Submit.sites,
    ⟨⟨sp,limit,base,third,second,first,usable,two,empty,level⟩,rfl,input.table,lt⟩,rfl,rfl⟩

theorem run {j : Nat} {s : State} (input : Inputs rs a low high s.mem) (h : Find.Ready rs j s) :
    let pick := (pending (lower a low) (upper a high) rs j).head?
    ∃ t, Route sites entry s (dest pick) t ∧
      Post rs.length (lower a low) (upper a high) pick s t := by
  obtain ⟨t,scan,found⟩ := Find.run h
  dsimp only
  cases eq : Find.findFrom rs j with
  | none =>
    rw [eq] at scan
    rw [Schedule.miss _ _ h.bound eq]
    exact ⟨t,((scan.left Low.sites).left Iterator.sites).right Start.resume,found.regs,
      Iterator.noChange found.mem,found.gp,fun _ bad => nomatch bad⟩
  | some i =>
    rw [eq] at scan
    obtain ⟨le,lt,_,_⟩ := Find.found eq
    obtain ⟨u,path,out⟩ := Submit.handle input scan found eq lt
    have stepped := path.right Start.resume
    rw [Schedule.hit _ _ eq lt,List.head?_append,List.head?_map,Iterator.visits_head]
    unfold pair
    cases choose : Iterator.seek (cut (source rs[i]) (lower a low)) (upper a high) none with
    | some x =>
      rw [choose] at stepped out
      exact ⟨u,stepped,Post.chosen out⟩
    | none =>
      rw [choose] at stepped out
      have kept := out.edit.inputs input
      obtain ⟨v,more,ready,mem,gp⟩ := restart kept out.row lt
      have current := Iterator.noChange mem
      obtain ⟨w,remainder,last⟩ := run (j := i+1) (s := v) (current.inputs kept) ready
      exact ⟨w,(stepped.thenRun more).thenRun remainder,
        last.prepend (out.edit.trans current) (gp.trans out.gp)⟩
termination_by rs.length-j

theorem afterRow (input : Inputs rs a low high s.mem)
    (row : AtRow s.regs rs.length i) (lt : i < rs.length) :
    let pick := (pending (lower a low) (upper a high) rs (i+1)).head?
    ∃ t, Route sites Start.resumePC s (dest pick) t ∧
      Post rs.length (lower a low) (upper a high) pick s t := by
  obtain ⟨v,start,ready,mem,gp⟩ := restart input row lt
  have edit := Iterator.noChange mem
  obtain ⟨t,rest,out⟩ := run (edit.inputs input) ready
  exact ⟨t,start.thenRun rest,out.prepend edit gp⟩

end M0.Runtime.FrameAllocator.Sweep
