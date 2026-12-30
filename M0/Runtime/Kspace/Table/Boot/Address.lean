import M0.Runtime.Kspace.Table.Boot.Encode
import M0.Runtime.Kspace.Table.DirectMap.PTE.Address.Spec

/-! Recover the exact slot, receiver and guard from the stack and
saved registers on return from the shared PTE encoder. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}
open PadIntegral (Read)
variable {word : PAddr}

theorem Encoded.destination (h : Encoded img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Address.Ready t (a+4096) 0 := by
  obtain ⟨w,⟨seen,u,v,prior,vacant,item⟩,done⟩ := h
  have counted : Counted img b v r a x := ⟨u,⟨s,seen,prior⟩,vacant⟩
  obtain ⟨held,_,_,_,record⟩ := counted.fields p cov small
  obtain ⟨_,setup,count⟩ := vacant
  have save (z val : PAddr) (h : Read imageBank v.mem z 8 val)
      (lo : initStackPA.toNat + Setup.depth cursorDepth + 24 ≤ (physical z).toNat) :
      Read imageBank t.mem z 8 val := by
    have below : (physical (Setup.sp cursorDepth + 8)).toNat + 16 =
        initStackPA.toNat + Setup.depth cursorDepth + 24 := by decide +kernel
    have keep := item.writes.keep h.2 (.inl (Nat.le_trans (Nat.le_of_eq below) lo))
    exact ⟨h.1,DirectMap.PTE.Encode.preserves cursorRoom (by decide +kernel)
      item done keep (Nat.le_trans (Nat.le_add_right _ _) lo)⟩
  have arg := prior.object.guard
  simp only [Cursor.New.Pack.selected,small,Bool.false_eq_true,↓reduceIte] at arg
  have guard : Read imageBank v.mem (Stack.addr cursorDepth + 48 + 40) 8 (Slot.va (a+4096) 0) := by
    refine ⟨arg.1,?_⟩
    have above := setup.above cursorRoom arg.2 (by decide +kernel)
    exact count.stack p held.frame above (by decide +kernel) (by decide +kernel)
  have base : t.regs.get 8 = Setup.parent cursorDepth + 24 :=
    (done.keep 8 (by decide)).trans ((item.keeps 8 (by decide)).trans
      ((count.keeps 8 (by decide)).trans setup.entryPtr))
  have ptr : t.regs.get 9 = Stack.addr cursorDepth + 48 + 40 := by
    rw [done.keep 9 (by decide),item.keeps 9 (by decide),count.keeps 9 (by decide),setup.guard,
      DirectMap.Check.guardVA,DirectMap.Check.offset,Cursor.New.Pack.selected,small]
    rfl
  have dst := save _ _ record.pte (by decide +kernel)
  refine ⟨?_,?_,?_,?_,held.frame.aligned⟩
  · rw [ptr]
    exact save _ _ guard (by decide +kernel)
  · rw [base]
    exact save _ _ record.slot (by decide +kernel)
  · rw [base]
    exact dst.1
  rw [base]
  exact ⟨0,dst.2⟩

end M0.Runtime.Kspace.Table.Boot
