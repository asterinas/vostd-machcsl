import M0.Runtime.Kspace.Table.Boot.Install.Series.Effects
import M0.Runtime.Kspace.Table.Boot.Install.Finish

/-! Read back the advanced position, live level, guard and count
after the final tag update and the caller's next request test. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap Linear Linear.Fill
open Install.Leaf (cursorBase)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

variable {q : Request}

variable {src : State}

theorem guardBounds (l : Page) :
    (physical cursorBase).toNat ≤ (physical (cursorBase + Check.slotOffset l)).toNat ∧
    (physical (cursorBase + Check.slotOffset l)).toNat + 8 ≤ (physical (cursorBase + 80)).toNat ∧
    (physical (cursorBase + Check.slotOffset l)).toNat + 8 =
      (physical (cursorBase + Check.slotOffset l + 8)).toNat ∧
    (physical (cursorBase + Check.slotOffset l + 8)).toNat + 8 ≤ (physical (cursorBase + 80)).toNat := by
  cases l with
  | base => decide +kernel
  | large d => cases d <;> decide +kernel

theorem moveFields (p : Plan b) (ready : Prepared b q s i) (back : Back b q src s v z i)
    (moved : Move q z w i) :
    Read imageBank w.mem (cursorBase + Check.slotOffset q.page) 8
      (if Forward.Advance.crosses q.page q.lock (q.address i) then 0 else 1) ∧
    Word w.mem (Slot.pa b q.node 0) 2 (BitVec.ofNat 16 (i+1)) := by
  have high := ready.ready.frame.afterDataAt p 0 (by decide)
  have keep {m n : Memory} {x : PAddr} {k : Nat} {c : BitVec 16}
      (edit : Writes m n x k) (old : Word m (Slot.pa b q.node 0) 2 c)
      (low : x.toNat + k ≤ Input.Tail.apPA.toNat := by decide +kernel) :=
    edit.keep old (.inl (Nat.le_trans low high))
  have tr := moved.trace
  obtain ⟨lo,hi,_⟩ := guardBounds q.page
  rw [BitVec.ofNat_add]
  split
  next yes =>
    rw [ite_eq_left yes] at tr
    obtain ⟨_,_,_,save,clear,level,value⟩ := tr.edits
    have empty := tr.empty
    rw [guardAddr] at empty clear
    have below := Nat.le_trans hi (show (physical (cursorBase + 80)).toNat ≤
      Input.Tail.apPA.toNat by decide +kernel)
    exact ⟨empty,keep value (keep level (keep clear (keep save back.count) below))⟩
  next no =>
    rw [ite_eq_right no] at tr
    obtain ⟨_,save,value⟩ := tr.edits
    have tag := back.guard.active
    exact ⟨⟨tag.1,value.keep (save.keep tag.2 (.inl (Nat.le_trans (by decide +kernel) lo)))
      (.inr hi)⟩,keep value (keep save back.count)⟩

theorem nextVA (ok : Valid q) (more : i < q.steps) :
    Forward.advanceAt (q.address i) q.page = q.address (i+1) := by
  unfold Request.address
  rw [Install.advanceVA (Page.fits_iff.mp (ok.span.fitAt more)).2.2]
  exact (succ q.page q.va i).1.symm

theorem result (p : Plan b) (ok : Valid q) (more : i < q.steps) (ready : Prepared b q s i)
    (out : Written b q s v i) (back : Back b q src s v z i)
    (moved : Move q z w i) (iter : Iterated q w u (i+1))
    (root : ∀ {r : RegMap}, DirectMap.Enter.Saved cursorDepth r s.mem → u.regs.get 8 = r.get 8) :
    Result b q s u (i+1) := by
  have effect := afterStep p ready out back moved iter
  have keep {x k v} (old : Read imageBank w.mem x k v)
      (below : (physical x).toNat + k ≤ (physical (Stack.addr cursorDepth + 208)).toNat :=
        by decide +kernel) : Read imageBank u.mem x k v :=
    ⟨old.1,iter.writes.keep old.2 (.inr below)⟩
  obtain ⟨lo,hi,eq,top⟩ := guardBounds q.page
  have order : (physical (cursorBase + 80)).toNat + 8 ≤ (physical (cursorBase + 104)).toNat :=
    by decide +kernel
  obtain ⟨level,guard⟩ := moved.levels back.ready order (by decide +kernel)
  obtain ⟨_,_,value,kept,_⟩ := moved.fields
  rw [nextVA ok more] at value
  obtain ⟨tag,count⟩ := moveFields p ready back moved
  have ptr := ready.ready.guard.descriptor
  have high := ready.ready.frame.afterDataAt p 0 (by decide)
  refine ⟨⟨⟨w,iter⟩,⟨keep value,?_,keep level,keep guard⟩,
    keep tag (Nat.le_trans hi (by decide +kernel)),?_,
    iter.writes.keep count (.inl (Nat.le_trans (by decide +kernel) high)),
    iter.gp.trans ((kept 3 (by decide)).trans (back.gp.trans ready.gp))⟩,effect,root⟩
  · exact effect.keep ready.stop (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)) (.inl (Nat.le_trans hi (by decide +kernel)))
  have base : (physical (Stack.addr cursorDepth)).toNat ≤ (physical cursorBase).toNat := by decide +kernel
  exact effect.keep ptr (by omega) (by omega) (.inr top) (.inl (Nat.le_of_eq eq))

end M0.Runtime.Kspace.Table.Boot.Install.Series
