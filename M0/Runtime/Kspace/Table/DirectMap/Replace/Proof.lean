import M0.Runtime.Kspace.Table.DirectMap.Replace.Spec
import M0.Runtime.Kspace.Table.DirectMap.Replace.Prologue.Proof
import M0.Runtime.Kspace.Table.DirectMap.Replace.Pass.Proof

/-! The argument record fills the 24 bytes immediately below the
callee saves. Both regions are below the cursor and mapping request. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d n i : Nat} {a limit pte va : PAddr} {m : Memory}

theorem layout (room : Cursor.Room d) (lower : 256 ≤ d) : Room (depth d) := by
  have := room.upper
  have := room.aligned
  unfold depth
  constructor <;> omega

theorem Ready.opening (h : Ready s a d limit va) : Prologue.Ready s (depth d) := by
  refine ⟨layout h.room h.lower,h.space,?_⟩
  rw [h.stack,Enter.sp,show depth d + 96 = d - 160 by
    have := h.lower
    unfold depth
    omega]

theorem Ready.objectAfter (h : Ready s a d limit va) {q : PAddr} {k : Nat}
    (edits : Writes s.mem m q k) (below : q.toNat + k ≤ initStackPA.toNat + d) :
    Cursor.New.Return.Object m a limit d (Stack.addr d + 48) va := by
  have cursor : (physical (Stack.addr d + 48)).toNat =
      initStackPA.toNat + (d+48) := (h.room.slot 48).2
  exact objectKeep h.room h.object edits
    (.inl (Nat.le_trans below (Nat.le_trans (by omega) (Nat.le_of_eq cursor.symm))))

theorem Ready.read (h : Ready s a d limit va) (post : Prologue.Post s u (depth d)) :
    Read.Ready u a limit d (Stack.addr d + 48) va := by
  refine ⟨post.cursor.trans h.cursor,(post.keeps 11 (by decide)).trans h.cursor,
    h.objectAfter post.writes ?_,h.aligned⟩
  have first : (Prologue.base (depth d)).toNat =
      initStackPA.toNat + (depth d + 48) := (Prologue.area h.opening.room).start
  have lower := h.lower
  have hi : initStackPA.toNat + (depth d + 48) + 48 ≤ initStackPA.toNat + d := by
    unfold depth
    omega
  exact Nat.le_trans (Nat.le_of_eq (congrArg (· + 48) first)) hi

theorem Ready.pass (h : Ready s a d limit va) (saved : Prologue.Post s u (depth d))
    (read : Read.Post u v limit d pte (Stack.addr d + 48) va i) :
    Pass.Ready v (depth d) (Check.guardVA limit d) pte (Table.Enter.ord i) :=
  ⟨h.opening.room,read.mem.symm ▸ saved.space,(read.keeps 2 (by decide)).trans saved.stack,
    read.guard,read.pte,read.slot⟩

theorem frameWrites (room : Room n) (first : Writes s.mem m (Prologue.base n) 48)
    (last : Writes m t.mem (Pass.base n) 24) : Writes s.mem t.mem (Pass.base n) 72 := by
  have pa : (Prologue.base n).toNat = initStackPA.toNat + (n+48) := (Prologue.area room).start
  have base : (Pass.base n).toNat = initStackPA.toNat + (n+24) := (Pass.area room).start
  exact (first.widen (by omega) (by omega)).trans (last.widen (by omega) (by omega))

theorem post (h : Ready s a d limit va) (saved : Prologue.Post s u (depth d))
    (read : Read.Post u v limit d pte (Stack.addr d + 48) va i)
    (call : Pass.Post v t (depth d) (Check.guardVA limit d) pte (Table.Enter.ord i)) :
    Post s t a d limit pte va i := by
  have room := h.opening.room
  have last : Writes u.mem t.mem (Pass.base (depth d)) 24 := by
    rw [← read.mem]
    exact call.writes
  have all := frameWrites (s := s) (t := t) room saved.writes last
  have keep (k : BitVec 5) (ok : k ∉ [1,2,8,9,10,11,13,14,15,18,19]) :
      t.regs.get k = s.regs.get k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    obtain ⟨k₁,k₂,k₈,k₉,k₁₀,k₁₁,k₁₃,k₁₄,k₁₅,k₁₈,k₁₉⟩ := ok
    rw [call.keeps,read.keeps,saved.keeps] <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,k₁,k₂,k₈,k₉,
        k₁₀,k₁₁,k₁₃,k₁₄,k₁₅,k₁₈,k₁₉,not_false_eq_true]
  have obj : Cursor.New.Return.Object t.mem a limit d (Stack.addr d + 48) va := by
    apply h.objectAfter all
    have pa : (Pass.base (depth d)).toNat =
        initStackPA.toNat + (depth d + 24) := (Pass.area room).start
    have lower := h.lower
    have hi : initStackPA.toNat + (depth d + 24) + 72 ≤ initStackPA.toNat + d := by
      unfold depth
      omega
    exact Nat.le_trans (Nat.le_of_eq (congrArg (· + 72) pa)) hi
  refine ⟨h.lower,call.ra,?_,?_,?_,call.result,call.entryPtr,(keep 12 (by decide)).trans h.item,
    (call.keeps 18 (by decide)).trans read.start,(call.keeps 19 (by decide)).trans read.level,
    keep,obj,call.record,saved.saved.keep room last,call.space,⟨_,saved.writes,last⟩,all⟩
  · rw [call.keeps 2 (by decide),read.keeps 2 (by decide),saved.stack]
  · rw [call.keeps 8 (by decide),read.receiver,saved.keeps 10 (by decide),h.receiver]
  rw [call.keeps 9 (by decide),read.keeps 9 (by decide),saved.cursor,h.cursor]

end M0.Runtime.Kspace.Table.DirectMap.Replace
