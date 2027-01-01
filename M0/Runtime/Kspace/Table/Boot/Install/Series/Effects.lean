import M0.Runtime.Kspace.Table.Boot.Install.Series.Frames

/-! Recover the exact edits from the replacement and both epilogues.
A move writes the cursor's VA. Only a crossing changes its guard slot. -/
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

abbrev Written (b : BootConfig) (q : Request) (s v : State) (i : Nat) :=
  Leaf.Post b s v q.node q.page (q.address i) (q.target i) q.word (q.index i) (BitVec.ofNat 16 i) q.exec

abbrev Back (b : BootConfig) (q : Request) (src s v z : State) (i : Nat) :=
  Leaf.Restored b src s v z q.node (q.address i) q.page q.lock (BitVec.ofNat 16 i)

abbrev Move (q : Request) (z w : State) (i : Nat) :=
  Forward.Advance.Post z w cursorBase (Stack.addr cursorDepth) (q.address i) q.page q.lock

abbrev Iterated (q : Request) (w u : State) (i : Nat) :=
  Largest.Next.IteratedAt q.mapper w u cursorDepth (q.target i) (q.address i) (q.bytes i)

variable {src : State}

theorem afterReturn (p : Plan b) (ready : Prepared b q s i) (out : Written b q s v i)
    (back : Back b q src s v z i) : Preserved b q s.mem z.mem := by
  refine ⟨?_,fun old lo hi _ _ => back.keep old
    (Nat.le_trans (by decide +kernel) lo) (Nat.le_trans hi (by decide +kernel))⟩
  obtain ⟨t,y,found,post⟩ := out.trace
  obtain ⟨_,_,before,node,after,_⟩ := post.edits p ready.ready.frame
  have prior := PTE.Return.visitWrites cursorRoom (by decide +kernel) found.visit
  rw [found.mem] at prior
  have start : ChildEdits b q.node s.mem y.mem := .stack .refl prior (by decide +kernel)
  have final := ((start.stack before (Nat.le_refl _)).count node).stack after (Nat.le_refl _)
  exact final.stack back.writes (by decide +kernel)

theorem guardAddr (l : Page) : Forward.Boundary.guardAddr cursorBase l =
    cursorBase + Check.slotOffset l := by
  cases l with
  | base => decide +kernel
  | large j => rfl

theorem afterMove (moved : Move q z w i) : Preserved b q z.mem w.mem := by
  have tr := moved.trace
  split at tr
  · obtain ⟨m₁,m₂,m₃,save,clear,level,value⟩ := tr.edits
    rw [guardAddr] at clear
    have below : (physical (cursorBase + Check.slotOffset q.page)).toNat + 8 ≤
        initStackPA.toNat + initStackSize := by
      cases q.page with
      | base => decide +kernel
      | large j => cases j <;> decide +kernel
    have saved : ChildEdits b q.node z.mem m₁ := .stack .refl save (by decide +kernel)
    refine ⟨((saved.stack clear below).stack level (by decide +kernel)).stack value
      (by decide +kernel),?_⟩
    intro x k v old lo hi av ap
    exact ⟨old.1,value.keep (level.keep (clear.keep (save.keep old.2
      (.inl (Nat.le_trans (by decide +kernel) lo))) ap) (.inr hi)) av⟩
  obtain ⟨m₁,save,value⟩ := tr.edits
  have saved : ChildEdits b q.node z.mem m₁ := .stack .refl save (by decide +kernel)
  refine ⟨saved.stack value (by decide +kernel),?_⟩
  intro x k v old lo _ av _
  exact ⟨old.1,value.keep (save.keep old.2 (.inl (Nat.le_trans (by decide +kernel) lo))) av⟩

theorem afterStep (p : Plan b) (ready : Prepared b q s i) (out : Written b q s v i)
    (back : Back b q src s v z i) (moved : Move q z w i) (iter : Iterated q w u (i+1)) :
    Preserved b q s.mem u.mem :=
  ((afterReturn p ready out back).trans (afterMove moved)).stack iter.writes
    (.inr (by decide +kernel)) (by decide +kernel)

end M0.Runtime.Kspace.Table.Boot.Install.Series
