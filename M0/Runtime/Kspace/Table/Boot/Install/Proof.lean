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
    Vacant.Ready b u a cursorDepth (.large (DirectMap.first b.limit)) 0 n pa i (direct pa) := by
  have guard := prior.held p cursorRoom h.held
  have req := prior.request cursorRoom h.request
  refine ⟨Setup.fromReplace cursorRoom (by decide +kernel) prior req guard,rfl,?_⟩
  exact prior.keep cursorRoom h.count (Nat.le_trans (by decide +kernel)
    (Nat.le_trans Cursor.Dfs.Root.stackBelow (guard.frame.afterDataAt p 0 (by decide))))

theorem Ready.insert (h : Ready b s a pa word i n f) (p : Plan b)
    (prior : DirectMap.Replace.Post s u a cursorDepth b.limit 0 (direct pa) i) :
    Insert.Ready b u a (.large (DirectMap.first b.limit)) pa word i n :=
  ⟨h.vacant p prior,⟨prior.keep cursorRoom h.isa.armed (by decide +kernel),
    prior.keep cursorRoom h.isa.mask (by decide +kernel)⟩,h.check,h.region,h.bound⟩

namespace Insert
variable {l : DirectMap.Page}

theorem Prepared.keep (h : Prepared b s t a l pa i n) (p : Plan b) (frame : Slot.Frame b a)
    {q : PAddr} {k : Nat} {value : BitVec (8*k)} (word : Report.Word s.mem q k value)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat)
    (hi : q.toNat + k ≤ Input.Tail.apPA.toNat) : Report.Word t.mem q k value := by
  obtain ⟨_,⟨_,setup,count⟩,item⟩ := h
  have read := setup.above cursorRoom word (Nat.le_trans (by decide +kernel) lo)
  have marked := count.keep read (.inl (Nat.le_trans (Count.resultLow cursorRoom setup.lower) lo))
    (.inr (Nat.le_trans hi (frame.afterDataAt p 0 (by decide))))
  exact item.writes.keep marked (.inl (Nat.le_trans (by decide +kernel) lo))

theorem Prepared.isa (h : Prepared b s t a l pa i n) (p : Plan b)
    (frame : Slot.Frame b a) (isa : DirectMap.PTE.Encode.ISA s.mem word) :
    DirectMap.PTE.Encode.ISA t.mem word :=
  ⟨h.keep p frame isa.armed (by decide +kernel) (by decide +kernel),
   h.keep p frame isa.mask (by decide +kernel) (by decide +kernel)⟩

theorem Encoded.destination (h : Encoded b s t a l pa word i n) (p : Plan b)
    (input : Ready b s a l pa word i n) : Address.Ready t a i := by
  have frame := input.vacant.request.frame
  obtain ⟨w,⟨v,vacant,item⟩,done⟩ := h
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
  let ref := DirectMap.Check.guardAt l cursorDepth + 8
  have pos : initStackPA.toNat + Setup.depth cursorDepth + 24 ≤ (physical ref).toNat ∧
      (physical ref).toNat + 8 ≤ initStackPA.toNat + initStackSize := by
    unfold ref
    cases l with
    | base => decide +kernel
    | large x => cases x <;> decide +kernel
  have guard : Read imageBank v.mem ref 8 (Slot.va a 0) := by
    have arg := setup.writes
    have desc := (Setup.Layout.descriptor ⟨cursorRoom,setup.lower⟩
      input.vacant.request.descriptor arg)
    exact ⟨desc.1,count.stack p frame desc.2 (.inl (by
      have low : (physical (Setup.parent cursorDepth + 8)).toNat + 1 ≤
          (physical ref).toNat := by
        unfold ref
        cases l with
        | base => decide +kernel
        | large x => cases x <;> decide +kernel
      exact low)) pos.2⟩
  have base : t.regs.get 8 = Setup.parent cursorDepth + 24 :=
    (done.keep 8 (by decide)).trans ((item.keeps 8 (by decide)).trans
      ((count.keeps 8 (by decide)).trans setup.entryPtr))
  have ptr : t.regs.get 9 = ref :=
    (done.keep 9 (by decide)).trans ((item.keeps 9 (by decide)).trans
      ((count.keeps 9 (by decide)).trans setup.guard))
  have dst := save _ _ record.pte (by decide +kernel)
  refine ⟨?_,?_,?_,?_,frame.aligned⟩
  · rw [ptr]
    exact save _ _ guard pos.1
  · rw [base]
    exact save _ _ record.slot (by decide +kernel)
  · rw [base]
    exact dst.1
  rw [base]
  exact ⟨0,dst.2⟩

end Insert

theorem Prepared.keep (h : Prepared b s t a pa i n) (p : Plan b) (frame : Slot.Frame b a)
    {q : PAddr} {k : Nat} {value : BitVec (8*k)} (word : Report.Word s.mem q k value)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat)
    (hi : q.toNat + k ≤ Input.Tail.apPA.toNat) : Report.Word t.mem q k value := by
  obtain ⟨u,v,prior,vacant,item⟩ := h
  have body : Insert.Prepared b u t a (.large (DirectMap.first b.limit)) pa i n := ⟨v,vacant,item⟩
  exact body.keep p frame
    (prior.keep cursorRoom word (Nat.le_trans (by decide +kernel) lo)) lo hi

end M0.Runtime.Kspace.Table.Boot.Install
