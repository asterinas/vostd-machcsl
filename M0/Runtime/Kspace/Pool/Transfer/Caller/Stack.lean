import M0.Runtime.Kspace.Pool.Transfer.Caller.Spec
import M0.Runtime.Kspace.Pool.Transfer.Layout
import M0.Runtime.Kspace.Pool.Transfer.Start

/-! Preserve the stack suffix owned by the caller. The two callbacks
may change allocator memory and all stack words below their own sp.
Only seven saved words are needed to recover this frame. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {α : Type} {w : Model α} {x y : α} {r : RegMap} {d k n reserve : Nat}
    {s t : State} {m u v : Memory}

theorem Room.child (h : Room reserve d k) (positive : 0 < k) : Room reserve (d-64) (k-1) := by
  obtain ⟨al,hi,lo⟩ := h
  constructor <;> omega

theorem Room.less (h : Room reserve d k) (le : n ≤ k) : Room reserve d n :=
  ⟨h.aligned,h.upper,Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)) _) h.lower⟩

theorem Room.frame (h : Room reserve d k) : FrameLayout d :=
  frameLayout _ h.aligned h.upper (by have := h.lower; omega)

theorem Effect.refl (m : Memory) (d : Nat) : Effect m m d := ⟨.refl _,fun old _ _ => old⟩

theorem Effect.trans (e : Effect m u d) (f : Effect u v d) : Effect m v d :=
  ⟨e.toShape.trans f.toShape,fun old lo hi => f.keep (e.keep old lo hi) lo hi⟩

theorem Effect.weaken (e : Effect m u n) (le : n ≤ d) : Effect m u d :=
  ⟨e.toShape,fun old lo hi => e.keep old (Nat.le_trans (Nat.add_le_add_left le _) lo) hi⟩

theorem Effect.space (e : Effect m u d) (old : Walk.StackSpace m) :
    Walk.StackSpace u := fun hit => e.has (old hit)

theorem Effect.saved (e : Effect m u (d-64)) (room : Room reserve d k)
    (old : Saved r (Stack.addr d) m) : Saved r (Stack.addr d) u := by
  intro i hi
  have here := room.frame
  have lo := room.lower
  have top := room.upper
  have start := here.start
  have mem : frame (Stack.addr d) + i.2.signExtend 64 ∈ places (Stack.addr d) :=
    List.mem_map_of_mem (f := fun j : BitVec 5 × BitVec 12 =>
      frame (Stack.addr d) + j.2.signExtend 64) hi
  have bounds := of_decide_eq_true (List.all_eq_true.mp here.bounds _ mem)
  exact ⟨(old i hi).1,e.keep (old i hi).2 (by omega) (by omega)⟩

theorem stackEdit (w : Model α) (room : Room w.reserve d k) {q size}
    (live : w.holds x m) (edit : Writes m u q size) (lo : initStackPA.toNat ≤ q.toNat)
    (hi : q.toNat + size ≤ initStackPA.toNat + d) :
    w.holds x u ∧ Effect m u d :=
  ⟨w.stack live (edit.widen lo (Nat.le_trans hi (Nat.add_le_add_left room.upper _))),
    edit.toShape,fun old above _ => edit.keep old (.inl (Nat.le_trans hi above))⟩

def Upper (r q : RegMap) := ∀ i ∈ [3,22,23,24,25,26,27], q.get i = r.get i

structure Live (w : Model α) (x : α) (r : RegMap) (d : Nat) (s : State) : Prop where
  stack : s.regs.get 2 = frame (Stack.addr d)
  caller : r.get 2 = Stack.addr d
  upper : Upper r s.regs
  saved : Saved r (Stack.addr d) s.mem
  space : Walk.StackSpace s.mem
  holds : w.holds x s.mem

theorem Live.change (h : Live w x r d s) (mem : t.mem = s.mem)
    (stack : t.regs.get 2 = s.regs.get 2) (upper : Upper s.regs t.regs) : Live w x r d t :=
  ⟨stack.trans h.stack,h.caller,fun i hi => (upper i hi).trans (h.upper i hi),
    mem.symm ▸ h.saved,mem.symm ▸ h.space,mem.symm ▸ h.holds⟩

theorem Live.back (h : Live w x r d s) (room : Room w.reserve d k)
    (post : Post w y (d-64) s t) : Live w y r d t := by
  refine ⟨(post.regs 2 (by decide)).trans h.stack,h.caller,?_,post.effect.saved room h.saved,
    post.effect.space h.space,post.holds⟩
  intro i hi
  have sub : ∀ j ∈ ([3,22,23,24,25,26,27] : List (BitVec 5)),
      j ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
  exact (post.regs i (sub i hi)).trans (h.upper i hi)

theorem startLive (h : Ready w x d k s) :
    let u := called s w.src w.dst (Stack.addr d) k
    Live w x s.regs d u ∧ Effect s.mem u.mem d := by
  have l := h.room.frame
  have call := (startAt h.toArgs h.space l.toSlots).2
  have start := l.start
  have lo := h.room.lower
  obtain ⟨live,edit⟩ := stackEdit w h.room h.holds call.writes (by omega) (by omega)
  refine ⟨⟨call.stack,h.stack,?_,call.saved,edit.space h.space,live⟩,edit⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.Kspace.Pool.Transfer.Caller
