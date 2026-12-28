import M0.Runtime.Allocation.CountNode

/-! An explicit disabled CPU status. The four-byte comparison falls
through to the false return before reading any other properties. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def rejectPC := KA.usableHarts + 0x82

structure Fail (bank : RamBank) (m : Memory) (a : PAddr) : Prop where
  f : ∀ st, ByteAt bank st m a 102
  letterA : ∀ st, ByteAt bank st m (a+1) 97
  i : ∀ st, ByteAt bank st m (a+2) 105
  l : ∀ st, ByteAt bank st m (a+3) 108

def afterFail (r : RegMap) :=
  (((((r.set 11 97).set 12 102).set 13 105).set 10 108).set 11 0x6100).set 11 0x6166

def failed (r : RegMap) :=
  let q := (((afterFail r).set 13 0x690000).set 10 0x6c000000).set 10 0x6c690000
  ((q.set 12 0x79617000).set 10 0x6c696166).set 11 0x79616b6f

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem compareFail (h : Saved b r st m i) (ptr : r.get 10 = a) (ok : Fail b.ram m a) :
    program.run b.ram comparePC (frame r st m) 1 = some (rejectPC,frame (failed r) st m) ∧
      Saved b (failed r) st m i := by
  let u := r.set 11 97
  let v := u.set 12 102
  let w := v.set 13 105
  have e₁ : effective r 10 1 = a+1 := by rw [effective,ptr]; rfl
  have e₂ : effective u 10 0 = a := by
    change r.get 10 + 0#64 = _
    rw [BitVec.add_zero,ptr]
  have e₃ : effective v 10 2 = a+2 := by
    change r.get 10 + 2#64 = _
    rw [ptr]
    rfl
  have e₄ : effective w 10 3 = a+3 := by
    change r.get 10 + 3#64 = _
    rw [ptr]
    rfl
  refine ⟨?_,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩
  rw [one Blocks.b110]
  simp only [sites,Blocks.b110,basic,Option.getD_some]
  rw [byteLoad false 11 10 1 (comparePC+4) (ok.letterA st) e₁]
  change Early.run _ (frame u st m) _ _ = _
  rw [byteLoad false 12 10 0 (comparePC+8) (ok.f st) e₂]
  change Early.run _ (frame v st m) _ _ = _
  rw [byteLoad false 13 10 2 (comparePC+12) (ok.i st) e₃]
  change Early.run _ (frame w st m) _ _ = _
  rw [byteLoad true 10 10 3 (comparePC+16) (ok.l st) e₄]
  rfl

def refused (r : RegMap) (x : PAddr) :=
  (((r.set 10 0).set 1 Pack.ret).set 8 x).set 2 sp

theorem rawReject (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (x : PAddr)
    (link : read st 0x3d18 8 = Pack.ret) (count : read st 0x3d10 8 = x) :
    let q := r.set 2 localSP
    program.run c.bank rejectPC (frame q st m) 1 = some (Pack.ret,frame (refused q x) st m) := by
  rw [show 0x3d18 = 0x3cf0+0x28 from (rfl : (0x3d18 : Nat) = _)] at link
  rw [show 0x3d10 = 0x3cf0+0x20 from (rfl : (0x3d10 : Nat) = _)] at count
  dsimp only
  rw [one Blocks.b111]
  simp only [sites,Blocks.b111,basic,Option.getD_some]
  rw [core (rejectPC+2) 10 0,
      Ascii.restore c 1 0x3cf0 0x28 (rejectPC+4) Pack.ret (by rfl)
        (by decide) (by decide +kernel) link,
      Ascii.restore c 8 0x3cf0 0x20 (rejectPC+6) x
        (by rfl) (by decide) (by decide +kernel) count]
  kernel_rfl

theorem liveReject (x : PAddr) (h : Live ((r.set 2 sp).set 8 x) i) : Live (refused r x) i := by
  apply h.keep
  · intro d hd
    have neq (v : Reg) (bad : v.toNat < 3 ∨ v.toNat = 10) : d ≠ v := by
      intro e
      subst d
      omega
    by_cases d8 : d = 8
    · subst d
      simp [refused,RegMap.get,RegMap.set]
    simp only [refused,RegMap.get,RegMap.set,ite_eq_right d8,ite_eq_right (neq 1 (by decide)),
      ite_eq_right (neq 2 (by decide)),ite_eq_right (neq 10 (by decide))]
  simp [refused,RegMap.get,RegMap.set]

theorem falseReturn {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) :
    program.run b.ram rejectPC (frame r st m) 1 =
      some (Pack.ret,frame (refused r (read st 0x3d10 8)) st m) ∧
      Live (refused r (read st 0x3d10 8)) i := by
  have eq := rawReject (Cpus.context p) r st m (read st 0x3d10 8) h.link rfl
  dsimp only at eq
  rw [set_known _ _ _ h.stack] at eq
  exact ⟨eq,liveReject (read st 0x3d10 8) h.live⟩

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
