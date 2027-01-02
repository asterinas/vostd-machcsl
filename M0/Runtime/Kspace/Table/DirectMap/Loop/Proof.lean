import M0.Runtime.Kspace.Table.DirectMap.Loop.Range

/-! Each loop tests its own saved length and reloads a0 from its own
next-address register. Selection and argument construction are shared. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Loop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open Iris.BI Iris.ProofMode
variable {s t u : State} {d : Nat} {pa va n limit : PAddr} {c : Mapper} {l : Page}

theorem SentAt.gp (h : SentAt c s t d pa va n) : t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,_,_,gp,out⟩ := h
  exact (out.keeps 3 (by cases c <;> decide)).trans gp.1

theorem Sent.gp (h : Sent s t d pa n) : t.regs.get 3 = s.regs.get 3 :=
  SentAt.gp (c := .linear) (pa := pa) (va := direct pa) (n := n) (d := d) h

theorem Sent.saved (h : Sent s t d pa n) : savedBounds t = savedBounds s := by
  obtain ⟨_,_,_,⟨_,bounds⟩,out⟩ := h
  exact (Prod.ext (out.keeps 9 (by decide)) (Prod.ext (out.keeps 18 (by decide)) (out.keeps 8 (by decide)))).trans bounds

theorem post_saved (h : Post s t d pa n) : savedBounds t = savedBounds s := by
  unfold Post at h
  split at h
  · rw [h]
    rfl
  exact Sent.saved h

theorem PostAt.gp (h : PostAt c s t d pa va n) : t.regs.get 3 = s.regs.get 3 := by
  unfold PostAt at h
  split at h
  · rw [h]
    rfl
  exact SentAt.gp h

theorem post_gp (h : Post s t d pa n) : t.regs.get 3 = s.regs.get 3 :=
  PostAt.gp (c := .linear) (pa := pa) (va := direct pa) (n := n) (d := d) h

theorem ReadyAt.choose (h : ReadyAt c s d pa va n) : Choose.ReadyAt c (s.set 10 pa) d pa va n := by
  cases c <;> exact ⟨h.room,h.space,h.stack,rfl,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩

theorem Ready.choose (h : Ready s d pa n) : Choose.Ready (s.set 10 pa) d pa (direct pa) n :=
  ReadyAt.choose h

theorem backAt (h : ReadyAt c s d pa va n) :
    Early.run (Mapper.returnPC c) s (testAt c) imageBank =
      some ((if n = 0 then finishedPCAt c else Mapper.choosePC c),s.set 10 pa) := by
  have check : bcond .BEQ (s.regs.get (Mapper.len c)) 0 = decide (n = 0) := by
    rw [h.size]
    exact Bool.eq_iff_iff.mpr (by simp [bcond])
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (testAt .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (testAt .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (testAt .kernel)) (by kernel_rfl)
  all_goals
    erw [PadIntegral.move pa (by exact h.address)]
  case' linear =>
    erw [PadIntegral.branch (dest := finishedPCAt .linear) (decide (n = 0))
      (by decide +kernel) (by exact check) (by kernel_rfl)]
  case' descriptors =>
    erw [PadIntegral.branch (dest := finishedPCAt .descriptors) (decide (n = 0))
      (by decide +kernel) (by exact check) (by kernel_rfl)]
  case' kernel =>
    erw [PadIntegral.branch (dest := finishedPCAt .kernel) (decide (n = 0))
      (by decide +kernel) (by exact check) (by kernel_rfl)]
  all_goals
    by_cases done : n = 0
    · rw [ite_eq_left done,decide_eq_true done]; rfl
    rw [ite_eq_right done,decide_eq_false done]; rfl

theorem back (h : Ready s d pa n) :
    Early.run returnPC s test imageBank =
      some ((if n = 0 then finishedPC else choosePC),s.set 10 pa) := backAt h

end M0.Runtime.Kspace.Table.DirectMap.Loop
