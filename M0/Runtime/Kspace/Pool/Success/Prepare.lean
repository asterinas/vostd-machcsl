import M0.Runtime.Kspace.Pool.Success.Stock
import M0.Runtime.Kspace.Pool.Split.Outside
import M0.Runtime.Kspace.Next.Spec

/-! Extract the state after detaching the head. All skipped orders
are empty by the search, and the ID source bound follows from the
initial list representation. Both branches supply the same facts
for the descriptor drop and the return to the outer allocator. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Detached (b : BootConfig) (m : Model) (req k : Nat) (a : PAddr)
    (s u : State) (sp : PAddr := Miss.stack) : Prop extends Split.Registers u a sp req k,
      Split.Data b u.mem a req k (Stock.pop m k) where
  effect : Effect s.mem u.mem sp
  layout : Layout sp
  single : Stock.Stored b s.mem m → Stock.Stored b u.mem (Stock.pop m k)
  gp : u.regs.get 3 = s.regs.get 3
  set : u.regs.get 10 = Buddy.set
  offset : u.regs.get 17 = BitVec.ofNat 64 k <<< 5
  address : u.regs.get 19 + u.regs.get 11 = a
  initial : Split.Interior b s.mem a k
  member : a ∈ m.heads k
  copy : ∀ {y}, Slot.Frame b y → Unlisted m y → Lists.Copy b s.mem u.mem y

abbrev pending (m : Model) (req k : Nat) (a : PAddr) :=
  Split.distribute a req k (Stock.pop m k)

structure Prepared (b : BootConfig) (m : Model) (req k : Nat) (a : PAddr)
    (s t : State) (split : Bool) (sp : PAddr := Miss.stack) : Prop where
  args : Finish.Ready b t split req a sp (pending m req k a).amount
  effect : Effect s.mem t.mem sp
  gp : t.regs.get 3 = s.regs.get 3
  interior : Split.Interior b t.mem a req
  tag : Word t.mem (Slot.pa b a 7) 8 0
  stored : Stock.Buckets b t.mem (pending m req k a)
  single : Stock.Stored b s.mem m → Stock.Stored b t.mem (pending m req k a)
  copy : Preserves b m (result m req k a) s.mem t.mem

variable {b : BootConfig} {s u t : State} {r : RegMap} {a sp : PAddr} {m : Model} {req k : Nat}

theorem Ready.lower (h : Ready b m req k a s r u) : req ≤ k :=
  h.index.symm ▸ (GlobalSearch.selected_spec m h.choice.small).lower

theorem Detached.ofRemove {xs} (p : Plan b) (old : Stock.Buckets b s.mem m)
    (head : m.heads k = a :: xs) (pop : Remove.Ready b s req k a xs (m.tag k))
    (post : Remove.Post b s u req k a xs (m.tag k))
    (stack : s.regs.get 2 = sp) (layout : Layout sp)
    (interior : Split.Interior b s.mem a k) (pub : Track.Published (Track.region b) s.mem)
    (space : Walk.StackSpace s.mem) (skipped : ∀ j, req ≤ j → j < k → m.heads j = [])
    (room : m.source.toNat + (k - req) ≤ 2^63 - 1) : Detached b m req k a s u sp := by
  have edit := removeEffect (sp := sp) p pop post
  refine ⟨⟨(post.keeps _ (by decide)).trans stack,post.requested,post.selected,post.cursor,
    post.minusOne⟩,⟨Split.Interior.afterRemove interior old p head pop post,post.owned,
    old.remove p head pop post,edit.track layout pub,fun ok => edit.has (space ok),pop.small,?_,room⟩,
    edit,layout,fun prior => prior.remove p head pop post,post.keeps _ (by decide),
    post.set,post.offset,post.address,interior,head.symm ▸ List.mem_cons_self,?_⟩
  · intro j lo hi
    simpa only [Stock.pop,Ne.symm (Nat.ne_of_lt hi),ite_false] using skipped j lo hi
  intro y frame out j x word ok
  have sep := out _ pop.small
  rw [head,List.mem_cons,not_or] at sep
  exact post.unaffected p pop frame (Ne.symm sep.1) sep.2 word ok

theorem splitLayout : Split.Layout Miss.stack := by constructor <;> decide +kernel
theorem dropLayout : Finish.Drop.Layout Miss.stack := by constructor <;> decide +kernel

theorem Ready.detach (h : Ready b m req k a s r u) (p : Plan b) :
    Detached b m req k a s u := by
  obtain ⟨xs,head,post⟩ := h.detached
  have choice := h.choice
  have selected : s.regs.get 18 = BitVec.ofNat 64 k := by
    rw [h.index]
    exact choice.chosen (h.index ▸ h.small)
  have pop := Remove.fromStored choice.stored choice.order selected choice.set h.lower h.small head
  have stack : s.regs.get 2 = Miss.stack := by
    rw [choice.saved.sp,h.stack]; rfl
  refine .ofRemove p (Stock.Stored.ofLists choice.stored).toBuckets head pop post stack
    ⟨dropLayout,splitLayout⟩ h.interior h.pub h.framed.space
    (fun _ lo hi => GlobalSearch.selected_skipped choice.stored choice.small lo (h.index ▸ hi)) ?_
  have bound := m.used_bound 32
  have issued := choice.stored.issued.count
  have small := h.small
  omega

theorem Detached.split (d : Detached b m req k a s u sp) (lt : req < k) :
    Split.Ready b u a sp req k (Stock.pop m k) :=
  ⟨d.toRegisters,d.toData,d.layout.split,lt,d.set,d.offset,d.address⟩

theorem Prepared.direct (d : Detached b m req req a s u sp) (dispatch : Finish.Dispatch s.mem) :
    Prepared b m req req a s u false sp := by
  have stored : Stock.Buckets b u.mem (pending m req req a) := by
    rw [pending,Split.distribute_done]
    exact d.stored
  exact ⟨⟨d.small,d.spAt,d.requested,d.cursor,⟨d.address,d.set⟩,d.interior.frame,stored.amount,
    d.owned.ref,d.owned.vtable,d.space,d.layout.drop,d.effect.dispatch d.layout dispatch⟩,
    d.effect,d.gp,d.interior,d.owned.tag,stored,
    (by rw [pending,Split.distribute_done]; exact d.single),fun f out _ => d.copy f out⟩

theorem Prepared.afterSplit (p : Plan b) (d : Detached b m req k a s u sp)
    (lt : req < k) (dispatch : Finish.Dispatch s.mem)
    (post : Split.Post b u t a sp req k (Stock.pop m k)) :
    Prepared b m req k a s t true sp := by
  have edit := d.effect.trans (splitEffect p (d.split lt) post)
  refine ⟨post.finish d.layout.drop (edit.dispatch d.layout dispatch),edit,
    (post.keeps 3 (by decide)).trans d.gp,post.interior,post.owned.tag,post.stored,
    (fun old => post.single p (d.split lt) (d.single old)),?_⟩
  intro y frame out other j x word idx
  have ne : a ≠ y := fun eq => out k d.small (eq ▸ d.member)
  refine post.copy p (d.split lt) frame ne ?_ (d.copy frame out word idx) idx
  intro i lo hi eq
  subst y
  rcases other with ⟨tag,nz,old⟩ | after
  · have clear := (d.initial.rightCell d.small hi).side.zero 7
    exact nz (congrArg Prod.fst (Option.some.inj (old.symm.trans clear)))
  exact after i (Nat.lt_trans hi d.small) (Split.distributed _ _ lo hi)

end M0.Runtime.Kspace.Pool.Success
