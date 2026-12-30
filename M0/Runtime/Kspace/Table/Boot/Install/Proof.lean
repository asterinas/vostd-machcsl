import M0.Runtime.Kspace.Table.Boot.Install.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Away

/-! The two PTE reads use the same live child. The second read
selects the record that survives the count update and the encoder. -/
namespace M0.Runtime.Kspace.Table.Boot.Install
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v : State} {a pa word : PAddr}
    {i : Nat} {n : BitVec 16} {f : Bytes}

open PadIntegral (Read)

theorem Ready.vacant (h : Ready b s a pa word i n f) (p : Plan b)
    (prior : DirectMap.Replace.Post s u a cursorDepth b.limit 0 (direct pa) i) :
    Vacant.Ready b u a cursorDepth b.limit 0 n pa i := by
  have guard := prior.held p cursorRoom h.held
  have req := prior.request cursorRoom h.request
  refine ⟨Setup.fromReplace cursorRoom (by decide +kernel) prior req guard,rfl,?_⟩
  exact prior.keep cursorRoom h.count (Nat.le_trans (by decide +kernel)
    (Nat.le_trans Cursor.Dfs.Root.stackBelow (guard.frame.afterDataAt p 0 (by decide))))

theorem Prepared.keep (h : Prepared b s t a pa i n) (p : Plan b) (frame : Slot.Frame b a)
    {q : PAddr} {k : Nat} {value : BitVec (8*k)} (word : Report.Word s.mem q k value)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat)
    (hi : q.toNat + k ≤ Input.Tail.apPA.toNat) : Report.Word t.mem q k value := by
  obtain ⟨_,_,prior,⟨_,setup,count⟩,item⟩ := h
  have saved := prior.keep cursorRoom word (Nat.le_trans (by decide +kernel) lo)
  have read := setup.above cursorRoom saved (Nat.le_trans (by decide +kernel) lo)
  have marked := count.keep read (.inl (Nat.le_trans (Count.resultLow cursorRoom setup.lower) lo))
    (.inr (Nat.le_trans hi (frame.afterDataAt p 0 (by decide))))
  exact item.writes.keep marked (.inl (Nat.le_trans (by decide +kernel) lo))

theorem Prepared.isa (h : Prepared b s t a pa i n) (p : Plan b)
    (frame : Slot.Frame b a) (isa : DirectMap.PTE.Encode.ISA s.mem word) :
    DirectMap.PTE.Encode.ISA t.mem word :=
  ⟨h.keep p frame isa.armed (by decide +kernel) (by decide +kernel),
   h.keep p frame isa.mask (by decide +kernel) (by decide +kernel)⟩

theorem Encoded.destination (h : Encoded b s t a pa word i n) (p : Plan b)
    (frame : Slot.Frame b a) (small : Cursor.wide b.limit = false) :
    Address.Ready t a i := by
  obtain ⟨w,⟨u,v,prior,vacant,item⟩,done⟩ := h
  have record := vacant.record p cursorRoom frame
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
  have guard : Read imageBank v.mem (Stack.addr cursorDepth + 48 + 40) 8 (Slot.va a 0) := by
    refine ⟨arg.1,?_⟩
    have above := setup.above cursorRoom arg.2 (by decide +kernel)
    exact count.stack p frame above (by decide +kernel) (by decide +kernel)
  have base : t.regs.get 8 = Setup.parent cursorDepth + 24 :=
    (done.keep 8 (by decide)).trans ((item.keeps 8 (by decide)).trans
      ((count.keeps 8 (by decide)).trans setup.entryPtr))
  have ptr : t.regs.get 9 = Stack.addr cursorDepth + 48 + 40 := by
    rw [done.keep 9 (by decide),item.keeps 9 (by decide),count.keeps 9 (by decide),setup.guard,
      DirectMap.Check.guardVA,DirectMap.Check.offset,Cursor.New.Pack.selected,small]
    rfl
  have dst := save _ _ record.pte (by decide +kernel)
  refine ⟨?_,?_,?_,?_,frame.aligned⟩
  · rw [ptr]
    exact save _ _ guard (by decide +kernel)
  · rw [base]
    exact save _ _ record.slot (by decide +kernel)
  · rw [base]
    exact dst.1
  rw [base]
  exact ⟨0,dst.2⟩


end M0.Runtime.Kspace.Table.Boot.Install
