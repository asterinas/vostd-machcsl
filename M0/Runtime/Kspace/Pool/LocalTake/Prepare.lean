import M0.Runtime.Kspace.Pool.LocalTake.Outside

/-! A detached block still owns its head and its full interior. The
two instruction paths join with the same reduced free lists, the
same ID source shared by both pools, and an unlinked descriptor. -/
namespace M0.Runtime.Kspace.Pool.LocalTake
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

structure Prepared (b : BootConfig) (s t : State) (d req k : Nat) (a base : PAddr)
    (g l : Model) (split : Bool) : Prop where
  args : Finish.Ready b t split req a (Stack.addr d) (pending l req k a).amount base 18
  effect : Effect base d s.mem t.mem
  gp : t.regs.get 3 = s.regs.get 3
  interior : Split.Interior b t.mem a req
  tag : Word t.mem (Slot.pa b a 7) 8 0
  stored : Local.Stored b t.mem base (globalAfter g l req k a) (pending l req k a)
  copy : Success.Preserves b l (result l req k a) s.mem t.mem
  outside : PreservesOutside b l s.mem t.mem

namespace Ready
variable {b : BootConfig} {s t u : State} {a y base : PAddr} {d req k : Nat}
    {xs : List PAddr} {r : RegMap} {g l : Model}
    (h : Ready b s r d req k a xs base g l)
    (plan : Plan b) (post : Detach.Post b s u req k a xs (l.tag k) base)
include h

theorem member : a ∈ l.heads k := h.head.symm ▸ List.mem_cons_self

theorem different (out : Success.Unlisted l y) : a ≠ y :=
  fun eq => out k h.detach.bound (eq ▸ h.member)

include plan post

theorem copy (frame : Slot.Frame b y) (out : Success.Unlisted l y) : Lists.Copy b s.mem u.mem y := by
  have sep := out k h.detach.bound
  rw [h.head,List.mem_cons,not_or] at sep
  intro j v w hi
  exact post.unaffected plan h.detach frame (Ne.symm sep.1) sep.2 w hi

theorem divide (lt : req < k) :
    Divide.Ready b u a (Stack.addr d) req k (Stock.pop l k) base 18 := by
  have edit := detachEffect (d := d) plan h.detach post
  have stock := post.stored plan h.detach h.held h.head h.separate.shared
  refine ⟨⟨(post.keeps _ (by decide)).trans (h.saved.sp.trans h.stack),post.requested,
      post.selected,post.cursor,post.minusOne⟩,
    ⟨post.interior plan h.detach h.held h.head h.interior,post.owned,stock.toBuckets,
      h.detach.table,h.separate.track,h.trackAfter edit,fun ok => edit.has (h.space ok),
      h.detach.small,?_,h.room⟩,h.split,lt,post.set,post.offset,post.address⟩
  intro j lo hi
  simpa only [Stock.pop,Ne.symm (Nat.ne_of_lt hi),ite_false] using h.skipped j lo hi

theorem direct (eq : req = k) : Prepared b s u d req k a base g l false := by
  subst k
  have edit := detachEffect (d := d) plan h.detach post
  have stock := post.stored plan h.detach h.held h.head h.separate.shared
  have stored : Local.Stored b u.mem base (globalAfter g l req req a) (pending l req req a) := by
    have sync : {g with source := l.source} = g := by rw [← h.held.shared]
    change Local.Stored b u.mem base {g with source := (pending l req req a).source}
      (pending l req req a)
    rw [pending,Split.distribute_done]
    exact sync.symm ▸ stock
  refine ⟨⟨h.detach.bound,(post.keeps _ (by decide)).trans (h.saved.sp.trans h.stack),
    post.requested,post.cursor,⟨post.address,post.set⟩,post.frame,stored.localAmount,
    post.owned.ref,post.owned.vtable,fun ok => edit.has (h.space ok),h.drop,h.dispatchAfter edit⟩,
    edit,post.keeps _ (by decide),post.interior plan h.detach h.held h.head h.interior,
    post.owned.tag,stored,(fun f out _ => h.copy plan post f out),h.detachOutside plan post⟩

theorem afterSplit (lt : req < k)
    (step : Divide.Post b u t a (Stack.addr d) req k (Stock.pop l k) base 18) :
    Prepared b s t d req k a base g l true := by
  have args := h.divide plan post lt
  have edit := (detachEffect plan h.detach post).trans (divideEffect plan args step)
  have stock := post.stored plan h.detach h.held h.head h.separate.shared
  refine ⟨step.finish h.drop (h.dispatchAfter edit),edit,
    (step.keeps 3 (by decide)).trans (post.keeps _ (by decide)),step.interior,step.owned.tag,
    step.storedLocal plan args stock h.separate.shared,?_,h.divideOutside plan post step⟩
  intro z frame out other j x word idx
  refine step.copy plan args frame (h.different out) ?_ (h.copy plan post frame out word idx) idx
  intro i lo hi same
  subst z
  rcases other with ⟨tag,nz,old⟩ | after
  · have clear := (h.interior.rightCell h.detach.bound hi).side.zero 7
    exact nz (congrArg Prod.fst (Option.some.inj (old.symm.trans clear)))
  exact after i (Nat.lt_trans hi h.detach.bound) (Split.distributed _ _ lo hi)

end Ready
end M0.Runtime.Kspace.Pool.LocalTake
