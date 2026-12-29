import M0.Code.Advance
import M0.Runtime.Allocation.CountNode

/-! The false return sites for two- and four-byte status mismatches
and incompatible lengths. Both restore the original tally. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem rawReject (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (x : PAddr)
    (link : read st 0x3d18 8 = Pack.ret) (count : read st 0x3d10 8 = x) :
    let q := r.set 2 localSP
    program.run c.bank rejectPC (frame q st m) 1 = some (Pack.ret,frame (back q x 0) st m) := by
  rw [show 0x3d18 = 0x3cf0+0x28 from (rfl : (0x3d18 : Nat) = _)] at link
  rw [show 0x3d10 = 0x3cf0+0x20 from (rfl : (0x3d10 : Nat) = _)] at count
  dsimp only
  rw [one Blocks.usableHarts_at46]
  simp only [sites,Blocks.usableHarts_at46,basic,Option.getD_some]
  rw [core (rv_next% rejectPC [1]) 10 0,
      Ascii.restore c 1 0x3cf0 0x28 (rv_next% rejectPC [2]) Pack.ret (by rfl)
        (by decide) (by decide +kernel) link,
      Ascii.restore c 8 0x3cf0 0x20 (rv_next% rejectPC [3]) x
        (by rfl) (by decide) (by decide +kernel) count]
  kernel_rfl

theorem falseReturn {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) :
    program.run b.ram rejectPC (frame r st m) 1 =
      some (Pack.ret,frame (back r (read st 0x3d10 8) 0) st m) ∧
      Live (back r (read st 0x3d10 8) 0) i := by
  have eq := rawReject (Cpus.context p) r st m (read st 0x3d10 8) h.link rfl
  dsimp only at eq
  rw [set_known _ _ _ h.stack] at eq
  exact ⟨eq,liveBack _ _ h.live⟩

/-- The early false path has a separate epilogue. It restores the same
saved count and link as the comparison failure. -/
theorem earlyReturn {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) :
    program.run b.ram shortRejectPC (frame r st m) 2 =
      some (Pack.ret,frame (back r (read st 0x3d10 8) 0) st m) ∧
      Live (back r (read st 0x3d10 8) 0) i := by
  have z : program.run b.ram shortRejectPC (frame r st m) 1 =
      some ((rv_next% shortRejectPC [1]),frame (r.set 10 0) st m) := by kernel_rfl
  exact ⟨transfer z (popZero p h),liveBack _ _ h.live⟩

theorem rejectStatus {n : Nat} {allowHigh : Bool} (p : Plan b allowHigh)
    (h : Saved b r st m i) (ptr : r.get 10 = a) (nz : a ≠ 0)
    (len : r.get 11 = Ascii.idx n) (bad : Status b.ram m a n false) :
    ∃ k t, program.run b.ram statusDone (frame r st m) k = some (Pack.ret,frame t st m) ∧
      Live t i ∧ t.get 10 = 0 := by
  cases bad with
  | four bytes =>
    obtain ⟨test,valid⟩ := length h (ptr ▸ nz) len
    obtain ⟨_,cmp,after⟩ := compare valid ptr bytes
    obtain ⟨back,resumed⟩ := falseReturn p after
    exact ⟨_,_,transfer test (transfer cmp back),resumed,rfl⟩
  | two bytes =>
    obtain ⟨test,valid⟩ := otherLength h (ptr ▸ nz) (by rw [len]; decide) false
      (by rw [len]; rfl)
    obtain ⟨_,cmp,after⟩ := compareOk valid ptr bytes
    obtain ⟨back,resumed⟩ := earlyReturn p after
    exact ⟨_,_,transfer test (transfer cmp back),resumed,rfl⟩
  | other four two =>
    obtain ⟨test,valid⟩ := otherLength h (ptr ▸ nz) (by rwa [len]) true
      (bne_iff_ne.mpr (by rwa [len]))
    obtain ⟨back,resumed⟩ := earlyReturn p valid
    exact ⟨_,_,transfer test back,resumed,rfl⟩

theorem skipUnusable (h : Live r i) (no : r.get 10 = 0) (tr : Traversal b (Cpus.memory st m)) :
    program.run b.ram Pack.ret (frame r st m) 2 = some (KA.fdtChild,frame (toChild r) st m) ∧
      AtNext b i m (toChild r) st st := by
  have step : program.step b.ram Pack.ret (frame (r.set 10 0) st m) =
      some (nextPC,frame (r.set 10 0) st m) := by kernel_rfl
  rw [set_known _ _ _ no] at step
  have call := childCall h b.ram (Cpus.memory st m)
  exact ⟨first step (first (k := 0) call.1 rfl),call.2,rfl,rfl,rfl,tr,Iterator.Kept.refl st⟩

end Usable

end M0.Runtime.Allocation.Processors
