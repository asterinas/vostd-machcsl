import M0.Runtime.Format.Epilogue.Spec

/-! Restore the two formatter frames with the same instruction proof. The
caller supplies the saved words, never the register values after loads. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped M0.FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

inductive Depth | inner | outer

def Depth.top : Depth → Nat | .inner => 14 | .outer => 0
def Depth.sp : Depth → PAddr | .inner => innerSP | .outer => localSP
def Depth.callerSP : Depth → PAddr | .inner => localSP | .outer => logSP
def Depth.resume : Depth → PAddr | .inner => returnPC | .outer => loggedPC

variable {d : Depth} {xs : Bytes} {r : RegMap} {m : Memory}

private theorem savedAt (s : SavedAt xs r d.top) (j : Nat) (off : PAddr)
    (hj : j < saved.length := by decide)
    (hit : ∀ a : Depth, (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (a.sp+off)) 8 = true := by intro a; cases a <;> decide +kernel)
    (pos : ∀ a : Depth, (physical (a.sp+off)).toNat - initStackPA.toNat =
      slot (a.top+j) := by intro a; cases a <;> decide +kernel) :
    Report.Word (Node.Cpus.memory xs m) (physical (d.sp+off)) 8 (r.get saved[j]) :=
  stackWord _ (s j hj) (hit d) (pos d)

def popRegs (d : Depth) (r q : RegMap) :=
  (saved.foldl (fun s k => s.set k (r.get k)) (q.set 10 0)).set 2 d.callerSP

theorem restored (d : Depth) (r q : RegMap) : Returned r (popRegs d r q) d.callerSP := by
  refine ⟨rfl,rfl,?_⟩
  intro k hk
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> kernel_rfl

private theorem popFrom (s : SavedAt xs r d.top) (ra : r.get 1 = d.resume) (q : RegMap) :
    Early.run restorePC (frame ((q.set 2 d.sp).set 10 0) xs m)
      (finishSites.drop 2) Allocation.imageBank =
      some (d.resume,frame (popRegs d r (q.set 2 d.sp)) xs m) := by
  dsimp only [finishSites,List.append_nil,List.cons_append,List.drop,List.nil_append]
  rw [load .ld 1 2 104 (d.sp+104) (restorePC+2) (savedAt s 0 104)
        (hl := by cases d <;> decide +kernel),
      load .ld 8 2 96 (d.sp+96) (restorePC+4) (savedAt s 1 96)
        (hl := by cases d <;> decide +kernel),
      load .ld 9 2 88 (d.sp+88) (restorePC+6) (savedAt s 2 88)
        (hl := by cases d <;> decide +kernel),
      load .ld 18 2 80 (d.sp+80) (restorePC+8) (savedAt s 3 80)
        (hl := by cases d <;> decide +kernel),
      load .ld 19 2 72 (d.sp+72) (restorePC+10) (savedAt s 4 72)
        (hl := by cases d <;> decide +kernel),
      load .ld 20 2 64 (d.sp+64) (restorePC+12) (savedAt s 5 64)
        (hl := by cases d <;> decide +kernel),
      load .ld 21 2 56 (d.sp+56) (restorePC+14) (savedAt s 6 56)
        (hl := by cases d <;> decide +kernel),
      load .ld 22 2 48 (d.sp+48) (restorePC+16) (savedAt s 7 48)
        (hl := by cases d <;> decide +kernel),
      load .ld 23 2 40 (d.sp+40) (restorePC+18) (savedAt s 8 40)
        (hl := by cases d <;> decide +kernel),
      load .ld 24 2 32 (d.sp+32) (restorePC+20) (savedAt s 9 32)
        (hl := by cases d <;> decide +kernel),
      load .ld 25 2 24 (d.sp+24) (restorePC+22) (savedAt s 10 24)
        (hl := by cases d <;> decide +kernel)]
  have readRA : r.get saved[0] = d.resume := ra
  unfold popRegs
  dsimp only [saved,List.foldl] at readRA ⊢
  rw [readRA,ra]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem pop (s : SavedAt xs r d.top) (ra : r.get 1 = d.resume) {q : RegMap}
    (sp : q.get 2 = d.sp) :
    Early.run successPC (frame q xs m) finishSites Allocation.imageBank =
      some (d.resume,frame (popRegs d r q) xs m) := by
  have step : Early.run successPC (frame q xs m) finishSites Allocation.imageBank =
      Early.run restorePC (frame (q.set 10 0) xs m) (finishSites.drop 2) Allocation.imageBank := by
    kernel_rfl
  have h := popFrom (m := m) s ra q
  rw [set_known q _ _ sp] at h
  exact step.trans h

end M0.Runtime.Format.Console
