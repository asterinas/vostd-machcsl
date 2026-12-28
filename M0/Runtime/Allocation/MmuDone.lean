import M0.Runtime.Allocation.MmuCompare

/-! A successful MMU comparison returns true to count_processors,
restores the previous 32-bit tally, and starts a device_type query. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def mmuDone := KA.usableHarts+0xb0
def diffCall := KA.usableHarts+0xbe

def compared (r : RegMap) :=
  let s := ((Device.tested r).set 11 (diffCall+0x1f000)).set 11 noneKey
  ((s.set 12 10).set 1 (diffCall+10+0x1a000)).set 1 diffRet

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem checkMmu (h : Saved b r st m i) (nz : r.get 10 ≠ 0) (len : r.get 11 = 10) :
    program.run b.ram mmuDone (frame r st m) 2 = some (KA.memcmp,frame (compared r) st m) ∧
      Saved b (compared r) st m i := by
  have head : program.run b.ram mmuDone (frame r st m) 1 =
      some (diffCall,frame (Device.tested r) st m) := by
    have e : (if (0#64).ult (r.get 10) then (1 : PAddr) else 0) = 1 := by
      have nonzero : (r.get 10).toNat ≠ 0 := fun he => nz (BitVec.eq_of_toNat_eq he)
      simp [BitVec.ult]
      exact nonzero
    have s : applyWord (· + ·) (r.get 11) (-10) = 0 := by
      rw [applyWord_eq,len]
      decide +kernel
    rw [one Blocks.b115]
    simp only [sites,Blocks.b115,basic,Option.getD_some]
    rw [core (mmuDone+2) 11 (applyWord (· + ·) (r.get 11) (-10)),s,
        core (mmuDone+6) 12 (if (0#64).ult (r.get 10) then 1 else 0),e]
    rfl
  have tail : program.run b.ram diffCall (frame (Device.tested r) st m) 1 =
      some (KA.memcmp,frame (compared r) st m) := by kernel_rfl
  exact ⟨transfer head tail,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩

def back (r : RegMap) (count : PAddr) :=
  let s := ((r.set 10 5).set 10 1).set 1 Pack.ret
  (s.set 8 count).set 2 sp

theorem rawBack (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (x : PAddr)
    (link : read st 0x3d18 8 = Pack.ret) (count : read st 0x3d10 8 = x) :
    let q := (r.set 2 localSP).set 10 5
    program.run c.bank diffRet (frame q st m) 1 = some (Pack.ret,frame (back q x) st m) := by
  rw [show 0x3d18 = 0x3cf0+0x28 from (rfl : (0x3d18 : Nat) = _)] at link
  rw [show 0x3d10 = 0x3cf0+0x20 from (rfl : (0x3d10 : Nat) = _)] at count
  dsimp only
  rw [one Blocks.b117]
  simp only [sites,Blocks.b117,basic,Option.getD_some]
  rw [core (diffRet+2) 10 5,core (diffRet+6) 10 1,
      Ascii.restore c 1 0x3cf0 0x28 (diffRet+8) Pack.ret (by rfl)
        (by decide) (by decide +kernel) link,
      Ascii.restore c 8 0x3cf0 0x20 (diffRet+10) x
        (by rfl) (by decide) (by decide +kernel) count]
  kernel_rfl

theorem liveBack (x : PAddr) (h : Live ((r.set 2 sp).set 8 x) i) : Live (back r x) i := by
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

theorem backToCount {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) (result : r.get 10 = 5) :
    program.run b.ram diffRet (frame r st m) 1 =
      some (Pack.ret,frame (back r (read st 0x3d10 8)) st m) ∧
      Live (back r (read st 0x3d10 8)) i := by
  have eq := rawBack (Cpus.context p) r st m (read st 0x3d10 8) h.link rfl
  dsimp only at eq
  rw [set_known _ _ _ h.stack,set_known _ _ _ result] at eq
  exact ⟨eq,liveBack (read st 0x3d10 8) h.live⟩

theorem nextQuery {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) (nz : r.get 10 ≠ 0)
    (len : r.get 11 = 10) (data : Diff b (Cpus.memory st m) (r.get 10) noneKey 6) :
    ∃ t, program.run b.ram mmuDone (frame r st m) 20 = some (KA.cpuProperty,frame t st m) ∧
      Live t i ∧ Query t sp Device.slot device 11 Device.ret := by
  obtain ⟨left,q⟩ := checkMmu h nz len
  obtain ⟨_,mid,u,ok⟩ := diff q rfl rfl data
  obtain ⟨back',live⟩ := backToCount p u ok
  obtain ⟨call,post⟩ := Device.enter live rfl b.ram (Cpus.memory st m)
  exact ⟨_,transfer left (transfer mid (transfer back' call)),post⟩

end Usable
end M0.Runtime.Allocation.Processors
