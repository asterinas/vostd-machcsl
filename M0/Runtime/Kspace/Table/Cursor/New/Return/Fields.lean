import M0.Runtime.Kspace.Table.Cursor.New.Return.Tail

/-! The byte stores are adjacent and disjoint from all thirteen
doublewords. The callee's protected footprint ends below the output. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {r q : RegMap} {d : Nat} {limit : PAddr} {m n : Memory}

theorem published (h : Ready s r d limit) :
    Writes s.mem (marked s d limit).mem (physical (output d)) 106 ∧
    (∀ c ∈ words s.regs d limit, Read imageBank (marked s d limit).mem c.1 8 c.2) ∧
    Read imageBank (marked s d limit).mem (output d + 104) 1 ((Cursor.level limit).setWidth 8) ∧
    Read imageBank (marked s d limit).mem (output d + 105) 1 ((Cursor.level limit).setWidth 8) := by
  let v := (Cursor.level limit).setWidth 8
  let m := (delivered s d limit).mem
  have blocks : Writes s.mem m (physical (output d)) 104 := footprint h.layout s.mem s.regs limit
  have first := Writes.store m (physical (output d + 104)) 1 v
  have second := Writes.store (put (physical (output d + 104)) 1 v m)
    (physical (output d + 105)) 1 v
  have origin := start h.layout
  have lo : (physical (output d + 104)).toNat = initStackPA.toNat + (d+208+104) :=
    (short h.layout 104 (by decide)).2.2
  have hi : (physical (output d + 105)).toNat = initStackPA.toNat + (d+208+105) :=
    (short h.layout 105 (by decide)).2.2
  refine ⟨((blocks.widen (Nat.le_refl _) (by omega)).trans
      (first.widen (by omega) (by omega))).trans (second.widen (by omega) (by omega)),
    ?_,⟨(short h.layout 104 (by decide)).1,second.keep
      (same (bytesReady h 104 (by decide)) v) (.inr (by omega))⟩,
    (short h.layout 105 (by decide)).1,same (first.has (bytesReady h 105 (by decide))) v⟩
  have ok := cells h.layout s.regs limit h.space
  intro c hit
  have pos := List.mem_map_of_mem (f := Prod.fst) hit
  have bound := of_decide_eq_true (List.all_eq_true.mp (within h.layout s.regs limit) _ pos)
  have word : Word m (physical c.1) 8 c.2 :=
    Borrow.saved ok (pointwise h.layout s.regs limit) c hit
  exact ⟨(ok _ pos).1,second.keep (first.keep word (.inr (by omega))) (.inr (by omega))⟩

end M0.Runtime.Kspace.Table.Cursor.New.Return
