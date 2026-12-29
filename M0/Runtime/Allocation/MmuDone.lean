import M0.Runtime.Allocation.MmuCompare

/-! The MMU comparison returns the nonzero bit of the low 32 bits
of memcmp, then restores the saved hart tally and return address. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def mmuDone := KA.usableHarts+0xb0
def diffCall := KA.usableHarts+0xbe

def otherPC := KA.usableHarts+0xde

def decision (yes : Bool) : PAddr := if yes then 1 else 0

def lengthTest (r : RegMap) (matchesWidth : Bool) :=
  let q := ((r.set 11 (r.get 11 - 10)).set 12 1).set 11 (decision matchesWidth)
  q.set 11 (decision matchesWidth)

def compared (r : RegMap) :=
  let s := (r.set 11 HartKeys.noneKey.upper).set 11 noneKey
  ((s.set 12 10).set 1 (PcRel.upper (diffCall+10) KA.memcmp)).set 1 diffRet

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem checkMmu (h : Saved b r st m i) (nz : r.get 10 ≠ 0) (width : Bool)
    (len : (r.get 11 == 10) = width) :
    program.run b.ram mmuDone (frame r st m) 1 =
      some (if width then diffCall else otherPC,frame (lengthTest r width) st m) ∧
      Saved b (lengthTest r width) st m i := by
  have e := Device.positiveSignal nz
  have test : (if (r.get 11 - 10).ult 1 then (1 : PAddr) else 0) = decision width :=
    Device.widthSignal len
  refine ⟨?_,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩
  rw [one Blocks.b115]
  simp only [sites,Blocks.b115,basic,Option.getD_some]
  rw [core (mmuDone+2) 11 (applyWord (· + ·) (r.get 11) (-10)),applyWord_eq,
      ← BitVec.sub_eq_add_neg,core (mmuDone+6) 12 (if (0#64).ult (r.get 10) then 1 else 0),e,
      core (mmuDone+10) 11 (if (r.get 11 - 10).ult 1 then 1 else 0),test]
  cases width <;> kernel_rfl

theorem compareCall (h : Saved b r st m i) :
    program.run b.ram diffCall (frame r st m) 1 = some (KA.memcmp,frame (compared r) st m) ∧
      Saved b (compared r) st m i := by
  refine ⟨?_,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩
  kernel_rfl

/-- Common restored state after the three return sites of usable_harts. -/
def back (r : RegMap) (count result : PAddr) :=
  (((r.set 10 result).set 1 Pack.ret).set 8 count).set 2 sp

theorem liveBack (x answer : PAddr) (h : Live ((r.set 2 sp).set 8 x) i) : Live (back r x answer) i := by
  apply h.keep
  · intro d hd
    have neq (v : Reg) (bad : v.toNat < 3 ∨ v.toNat = 10) : d ≠ v := by
      intro e
      subst d
      omega
    by_cases d8 : d = 8
    · subst d
      simp [back,RegMap.get,RegMap.set]
    simp only [back,RegMap.get,RegMap.set,ite_eq_right d8,ite_eq_right (neq 1 (by decide)),
      ite_eq_right (neq 2 (by decide)),ite_eq_right (neq 10 (by decide))]
  simp [back,RegMap.get,RegMap.set]

theorem backToCount {allowHigh yes : Bool} (p : Plan b allowHigh) (h : Saved b r st m i)
    (result : (Compare.narrowed (r.get 10) != 0) = yes) :
    ∃ q, program.run b.ram diffRet (frame r st m) 1 = some (Pack.ret,frame q st m) ∧
      Live q i ∧ q.get 10 = decision yes := by
  let z := Compare.narrowed (r.get 10)
  have answer : (if (0#64).ult z then (1 : PAddr) else 0) = decision yes := by
    have same : (0#64).ult z = yes := by
      rw [← result]
      change (0#64).ult z = (z != 0)
      by_cases neq : z = 0
      · rw [neq]; decide +kernel
      have pos : z.toNat ≠ 0 := fun he => neq (BitVec.eq_of_toNat_eq he)
      rw [bne_iff_ne.mpr neq]
      simp only [BitVec.ult,decide_eq_true_eq]
      exact Nat.pos_of_ne_zero pos
    rw [same]
    rfl
  refine ⟨back r (read st 0x3d10 8) (decision yes),?_,liveBack _ _ h.live,rfl⟩
  change program.run (Cpus.context p).bank _ _ 1 = _
  rw [one Blocks.b117]
  simp only [sites,Blocks.b117,basic,Option.getD_some]
  rw [core (diffRet+2) 10 (Compare.narrowed (r.get 10 + 0#64)),BitVec.add_zero,
      core (diffRet+6) 10 (if (0#64).ult (Compare.narrowed (r.get 10)) then 1 else 0)
        (ok := by intro mem; kernel_rfl),answer,RegMap.set_set_same]
  have sp' : (r.set 10 (decision yes)).get 2 = localSP := h.stack
  rw [Ascii.restore (Cpus.context p) 1 0x3cf0 0x28 (diffRet+8) Pack.ret sp'
        (by decide) (by decide +kernel) h.link,
      Ascii.restore (Cpus.context p) 8 0x3cf0 0x20 (diffRet+10) (read st 0x3d10 8)
        (by exact sp') (by decide) (by decide +kernel) rfl]
  have set : (r.set 10 (decision yes)).set 2 localSP = r.set 10 (decision yes) :=
    set_known _ _ _ sp'
  unfold back
  rw [← set]
  rfl

/-- The missing MMU property joins the early status rejection after
the instruction that clears a0. Both callers arrive here with a0 = 0. -/
theorem popZero {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) :
    program.run b.ram (shortRejectPC+2) (frame (r.set 10 0) st m) 1 =
      some (Pack.ret,frame (back r (read st 0x3d10 8) 0) st m) := by
  have step : program.run (Cpus.context p).bank (shortRejectPC+2)
      (frame ((r.set 2 localSP).set 10 0) st m) 1 =
      some (Pack.ret,frame (back (r.set 2 localSP) (read st 0x3d10 8) 0) st m) := by
    rw [one Blocks.b704]
    simp only [sites,Blocks.b704,basic,Option.getD_some]
    rw [Ascii.restore (Cpus.context p) 1 0x3cf0 0x28 (shortRejectPC+4) Pack.ret
          (by rfl) (by decide) (by decide +kernel) h.link,
        Ascii.restore (Cpus.context p) 8 0x3cf0 0x20 (shortRejectPC+6) (read st 0x3d10 8)
          (by rfl) (by decide) (by decide +kernel) rfl]
    kernel_rfl
  rw [set_known _ _ _ h.stack] at step
  exact step

theorem otherWidth {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) :
    program.run b.ram otherPC (frame r st m) 1 =
      some (Pack.ret,frame (back r (read st 0x3d10 8) 1) st m) := by
  have step : program.run (Cpus.context p).bank otherPC (frame (r.set 2 localSP) st m) 1 =
      some (Pack.ret,frame (back (r.set 2 localSP) (read st 0x3d10 8) 1) st m) := by
    rw [one Blocks.b767]
    simp only [sites,Blocks.b767,basic,Option.getD_some]
    rw [core (otherPC+2) 10 1,
        Ascii.restore (Cpus.context p) 1 0x3cf0 0x28 (otherPC+4) Pack.ret
          (by rfl) (by decide) (by decide +kernel) h.link,
        Ascii.restore (Cpus.context p) 8 0x3cf0 0x20 (otherPC+6) (read st 0x3d10 8)
          (by rfl) (by decide) (by decide +kernel) rfl]
    kernel_rfl
  rw [set_known _ _ _ h.stack] at step
  exact step

theorem Mode.run {allowHigh enabled : Bool} {n : Nat} (p : Plan b allowHigh)
    (h : Saved b r st m i) (ptr : r.get 10 = a) (nz : a ≠ 0)
    (len : r.get 11 = Ascii.idx n) (mode : Mode b m a n enabled) :
    ∃ k t, program.run b.ram mmuDone (frame r st m) k = some (Pack.ret,frame t st m) ∧
      Live t i ∧ t.get 10 = decision enabled := by
  cases mode with
  | compare scan =>
    obtain ⟨test,live⟩ := checkMmu h (ptr ▸ nz) true (beq_iff_eq.mpr len)
    obtain ⟨call,frame⟩ := compareCall live
    obtain ⟨k,z,cmp,answer⟩ := scan st
    rw [← ptr] at cmp
    obtain ⟨u,body,kept,raw⟩ := compareMode frame rfl rfl cmp
    obtain ⟨v,ret,out⟩ := backToCount (yes := enabled) p kept (by rw [raw]; exact answer)
    exact ⟨_,v,transfer test (transfer call (transfer body ret)),out⟩
  | other mismatch =>
    obtain ⟨test,live⟩ := checkMmu h (ptr ▸ nz) false (beq_eq_false_iff_ne.mpr (by rwa [len]))
    exact ⟨_,_,transfer test (otherWidth p live),liveBack _ _ live.live,rfl⟩

end Usable
end M0.Runtime.Allocation.Processors
