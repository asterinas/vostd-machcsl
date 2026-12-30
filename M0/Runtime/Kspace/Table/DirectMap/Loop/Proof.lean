import M0.Runtime.Kspace.Table.DirectMap.Loop.Spec

/-! The compiler tests the remaining length before selecting a new
size. A nonempty suffix always admits a 4 KiB page. No new alignment,
non-wrapping or capacity premise is necessary at a later iteration. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Loop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open Iris.BI Iris.ProofMode
variable {s t u : State} {d : Nat} {pa n limit : PAddr}

theorem Range.address (h : Range limit pa n) :
    (direct pa).toNat = 0xffff800000000000 + pa.toNat := by
  have high := h.bounds.high
  have low := h.account
  change (0xffff800000000000 + pa.toNat) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem Range.ne (h : Range limit pa n) : direct pa ≠ 0 := by
  intro eq
  have addr := h.address
  rw [eq] at addr
  change 0 = 0xffff800000000000 + pa.toNat at addr
  omega

theorem Range.base (h : Range limit pa n) (more : n ≠ 0) :
    Page.base.Fits pa (direct pa) n := by
  have high := h.bounds.aligned
  have start := h.aligned
  have account := h.account
  have pos : n.toNat ≠ 0 := fun eq => more (BitVec.eq_of_toNat_eq eq)
  rw [Page.fits_iff,h.address]
  change 4096 ≤ n.toNat ∧ _ ∧ (0xffff800000000000 + pa.toNat) % 4096 = 0
  exact ⟨by omega,start,by omega⟩

theorem Sent.gp (h : Sent s t d pa n) : t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,_,_,gp,out⟩ := h
  exact (out.keeps 3 (by decide)).trans gp.1

theorem Sent.saved (h : Sent s t d pa n) : savedBounds t = savedBounds s := by
  obtain ⟨_,_,_,⟨_,bounds⟩,out⟩ := h
  exact (Prod.ext (out.keeps 9 (by decide)) (out.keeps 18 (by decide))).trans bounds

theorem post_saved (h : Post s t d pa n) : savedBounds t = savedBounds s := by
  unfold Post at h
  split at h
  · rw [h]
    rfl
  exact Sent.saved h

theorem post_gp (h : Post s t d pa n) : t.regs.get 3 = s.regs.get 3 := by
  unfold Post at h
  split at h
  · rw [h]
    rfl
  exact Sent.gp h

theorem Sent.progress (h : Sent s t d pa n) (range : Range limit pa n) (more : n ≠ 0) :
    Range limit (t.regs.get 25) (t.regs.get 19) ∧
    t.regs.get 20 = direct (t.regs.get 25) ∧
    (t.regs.get 19).toNat < n.toNat ∧
    (t.regs.get 25).toNat = pa.toNat + (selected pa n).width ∧
    (t.regs.get 19).toNat + (selected pa n).width = n.toNat := by
  obtain ⟨_,_,_,_,sent⟩ := h
  have fits := (Page.fits_iff.mp (largest_fits (range.base more))).1
  obtain ⟨target,account,smaller,offset,left⟩ := sent.linear range.bounds range.account fits
  have align := sent.aligned range.bounds range.account fits range.aligned
  exact ⟨⟨range.bounds,account,align.1⟩,target,smaller,offset,left⟩

theorem Ready.choose (h : Ready s d pa n) : Choose.Ready (s.set 10 pa) d pa (direct pa) n :=
  ⟨h.room,h.space,h.stack,rfl,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩

theorem back (h : Ready s d pa n) :
    Early.run returnPC s test imageBank =
      some ((if n = 0 then finishedPC else choosePC),s.set 10 pa) := by
  have check : bcond .BEQ (s.regs.get 19) 0 = decide (n = 0) := by
    rw [h.size]
    exact Bool.eq_iff_iff.mpr (by simp [bcond])
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [PadIntegral.move pa (by exact h.address),
    PadIntegral.branch (dest := finishedPC) (decide (n = 0)) (by decide +kernel)
      (by exact check) (by kernel_rfl)]
  by_cases done : n = 0
  · rw [ite_eq_left done,decide_eq_true done]; rfl
  rw [ite_eq_right done,decide_eq_false done]; rfl

end M0.Runtime.Kspace.Table.DirectMap.Loop
