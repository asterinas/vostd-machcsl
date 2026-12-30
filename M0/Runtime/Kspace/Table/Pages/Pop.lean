import M0.Runtime.Kspace.Table.Pages.Spec

/-! The charged page and the unconsumed entries are disjoint from
the five-register spill and from all cache bookkeeping writes. The
accounting conclusion uses naturals despite the modular AMO. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
namespace Pages

theorem debit (h : Pages b m (xs ++ [a]) old) :
    (old-4096).toNat + 4096 = old.toNat ∧ xs.length * 4096 ≤ (old-4096).toNat := by
  have lower := h.funded
  rw [List.length_append,List.length_singleton] at lower
  have le : (4096 : PAddr) ≤ old := by
    change 4096 ≤ old.toNat
    omega
  rw [BitVec.toNat_sub_of_le le,show (4096 : PAddr).toNat = 4096 from rfl]
  omega

theorem away {q : PAddr} {k : Nat} (room : Cache.Request.Room d)
    (high : Input.Tail.apPA.toNat ≤ q.toNat) : Cache.Request.Away d q k :=
  ⟨.inl (Nat.le_trans room.below (Nat.le_trans (by decide +kernel) high)),
    .inl (Nat.le_trans (by decide +kernel) high),.inl (Nat.le_trans (by decide +kernel) high),
    .inl (Nat.le_trans (by decide +kernel) high)⟩

theorem pop (h : Pages b s.mem (xs ++ [a]) old) (p : Plan b)
    (room : Cache.Request.Room d) (out : Cache.Request.Post s t d xs a old) :
    Pages b t.mem xs (old-4096) ∧ Slot.Frame b a ∧ Slot.Cell b t.mem a := by
  have all (q) (hq : q ∈ xs ++ [a]) : Slot.Frame b q ∧ Slot.Cell b t.mem q := by
    obtain ⟨frame,cell⟩ := h.cells q hq
    refine ⟨frame,Lists.Copy.cell ?_ cell⟩
    intro j v word small
    exact out.keep word (away room (frame.afterDataAt p j small))
  have word {pa : PAddr} {v} (before : Word s.mem pa 8 v)
      (hi : initRoPA.toNat ≤ pa.toNat) (sep : Cache.Hit.Outside pa 8) : Word t.mem pa 8 v :=
    out.keep before ⟨.inl (Nat.le_trans room.below hi),sep⟩
  refine ⟨⟨h.debit.2,out.stock,⟨word h.bounds.beginAt ?_ ?_,word h.bounds.endAt ?_ ?_⟩,
    fun q hq => all q (List.mem_append_left _ hq),fun i => out.shape.has (h.slots i)⟩,all a (by simp)⟩
  all_goals try unfold Cache.Hit.Outside
  all_goals decide +kernel

end Pages
end M0.Runtime.Kspace.Table
