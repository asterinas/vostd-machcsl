import M0.Code.Advance
import M0.Runtime.Format.Epilogue.Spec

/-! Restore the two formatter frames with the same instruction proof. The
caller supplies the saved words, never the register values after loads. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped M0.FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 9800000

def returnAddr : Layer → PAddr | .inner => returnPC | .outer => loggedPC

variable {d : LogFrame} {l : Layer} {xs : Bytes} {r : RegMap} {m : Memory}

private theorem savedAt (s : SavedAt xs r l.first d) (j : Nat) (off : PAddr)
    (hj : j < saved.length := by decide)
    (hit : ∀ (p : LogFrame) (a : Layer), (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (a.sp p+off)) 8 = true := by intro p a; cases p <;> cases a <;> decide +kernel)
    (pos : ∀ (p : LogFrame) (a : Layer), (physical (a.sp p+off)).toNat - initStackPA.toNat =
      Spill.slot p.top (a.first+j) := by intro p a; cases p <;> cases a <;> decide +kernel) :
    Report.Word (Node.Cpus.memory xs m) (physical (l.sp d+off)) 8 (r.get saved[j]) :=
  stackWord _ (s j hj) (hit d l) (pos d l)

def popRegs (d : LogFrame) (l : Layer) (r q : RegMap) :=
  (saved.foldl (fun s k => s.set k (r.get k)) (q.set 10 0)).set 2 (l.caller d)

theorem restored (d : LogFrame) (l : Layer) (r q : RegMap) : Returned r (popRegs d l r q) (l.caller d) := by
  refine ⟨rfl,rfl,?_⟩
  intro k hk
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> kernel_rfl

private theorem popFrom (s : SavedAt xs r l.first d) (ra : r.get 1 = (returnAddr l)) (q : RegMap) :
    Early.run restorePC (frame ((q.set 2 (l.sp d)).set 10 0) xs m)
      (finishSites.drop 2) Allocation.imageBank =
      some ((returnAddr l),frame (popRegs d l r (q.set 2 (l.sp d))) xs m) := by
  dsimp only [finishSites,List.append_nil,List.cons_append,List.drop,List.nil_append]
  rw [load .ld 1 2 104 ((l.sp d)+104) (rv_next% restorePC [1]) (savedAt s 0 104)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 8 2 96 ((l.sp d)+96) (rv_next% restorePC [2]) (savedAt s 1 96)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 9 2 88 ((l.sp d)+88) (rv_next% restorePC [3]) (savedAt s 2 88)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 18 2 80 ((l.sp d)+80) (rv_next% restorePC [4]) (savedAt s 3 80)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 19 2 72 ((l.sp d)+72) (rv_next% restorePC [5]) (savedAt s 4 72)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 20 2 64 ((l.sp d)+64) (rv_next% restorePC [6]) (savedAt s 5 64)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 21 2 56 ((l.sp d)+56) (rv_next% restorePC [7]) (savedAt s 6 56)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 22 2 48 ((l.sp d)+48) (rv_next% restorePC [8]) (savedAt s 7 48)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 23 2 40 ((l.sp d)+40) (rv_next% restorePC [9]) (savedAt s 8 40)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 24 2 32 ((l.sp d)+32) (rv_next% restorePC [10]) (savedAt s 9 32)
        (hl := by cases d <;> cases l <;> decide +kernel),
      load .ld 25 2 24 ((l.sp d)+24) (rv_next% restorePC [11]) (savedAt s 10 24)
        (hl := by cases d <;> cases l <;> decide +kernel)]
  have readRA : r.get saved[0] = (returnAddr l) := ra
  unfold popRegs
  dsimp only [saved,List.foldl] at readRA ⊢
  rw [readRA,ra]
  show Early.run _ _ _ _ = some _
  cases d <;> cases l <;> kernel_rfl

theorem pop (s : SavedAt xs r l.first d) (ra : r.get 1 = (returnAddr l)) {q : RegMap}
    (sp : q.get 2 = (l.sp d)) :
    Early.run successPC (frame q xs m) finishSites Allocation.imageBank =
      some ((returnAddr l),frame (popRegs d l r q) xs m) := by
  have step : Early.run successPC (frame q xs m) finishSites Allocation.imageBank =
      Early.run restorePC (frame (q.set 10 0) xs m) (finishSites.drop 2) Allocation.imageBank := by
    kernel_rfl
  have h := popFrom (m := m) s ra q
  rw [set_known q _ _ sp] at h
  exact step.trans h

end M0.Runtime.Format.Console
