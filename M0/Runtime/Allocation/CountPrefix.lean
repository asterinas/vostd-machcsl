import M0.Code.Advance
import M0.Runtime.Allocation.CountMarker

/-! The marker at index three is in bounds. Check it a second time
as the compiled split routine does and dispatch the three-byte key. -/

namespace M0.Runtime.Allocation.Processors.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

def indexed (r : RegMap) := ((r.set 11 3).set 11 3).set 26 4
def checked (r : RegMap) (a : PAddr) := ((indexed r).set 10 (a+3)).set 10 64
def matched (r : RegMap) (a : PAddr) :=
  let s := (((checked r a).set 12 3).set 10 a).set 11 key
  (s.set 1 (PcRel.upper (rv_next% comparePC [3]) KA.memcmp)).set 1 (rv_pc% KA.processorCount [98])

variable {b : BootConfig} {r : RegMap} {m : Memory} {a : PAddr} {i : Nat}

theorem index (h10 : r.get 10 = 0xfffffffffffffffd) (h26 : r.get 26 = 0)
    (lo : 3 < (r.get 27).toNat) (bank : RamBank) (m : Memory) :
    program.step bank markerPC ⟨r,m⟩ = some ((rv_pc% KA.processorCount [86]),⟨indexed r,m⟩) := by
  let q := (r.set 10 0xfffffffffffffffd).set 26 0
  have eq : program.step bank markerPC ⟨q,m⟩ =
      (Act.run (rv_next% markerPC [3]) (rv_pc% KA.processorCount [86]) ⟨indexed q,m⟩
        (.core (.simple (.branch .BGEU 11 27 0x1fae))) bank).bind (suffixRun processorCount_at82 4 bank) := by
    unfold q
    kernel_rfl
  unfold q at eq
  rw [set_known _ _ _ h10,set_known _ _ _ h26] at eq
  have ok : MachCSL.bcond .BGEU ((indexed r).get 11) ((indexed r).get 27) = false := by
    change (!(3#64).ult (r.get 27)) = false
    rw [Bool.not_eq_false',BitVec.ult_iff_toNat_lt]
    exact lo
  rw [eq,branch (pc := (rv_next% markerPC [3])) (k := 0x1fae) ok]
  rfl

theorem confirm (ptr : r.get 20 = a) (mark : Byte b m (a+3) 64)
    (lo : 3 < (r.get 27).toNat) :
    program.step b.ram (rv_pc% KA.processorCount [86]) ⟨indexed r,m⟩ =
      some ((rv_pc% KA.processorCount [89]),⟨checked r a,m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.processorCount [86]) ⟨indexed r,m⟩ =
      (Act.run (rv_pc% KA.processorCount [87]) (rv_pc% KA.processorCount [88])
        ⟨(indexed r).set 10 (applyWord (· + ·) (r.get 20) 3),m⟩
        (.load .lbu 10 10 0) b.ram).bind (suffixRun processorCount_at86 2 b.ram) := by kernel_rfl
  have addr : ((indexed r).set 10 (a+3)).get 10 + BitVec.signExtend 64 (0#12) = a+3 :=
    BitVec.add_zero _
  have tail : suffixRun processorCount_at86 2 b.ram ((rv_pc% KA.processorCount [88]),⟨checked r a,m⟩) =
      (Act.run (rv_pc% KA.processorCount [88]) (rv_pc% KA.processorCount [89]) ⟨checked r a,m⟩
        (.core (.simple (.branch .BLTU 27 26 8))) b.ram).bind (suffixRun processorCount_at86 3 b.ram) := by
    kernel_rfl
  have ok : MachCSL.bcond .BLTU ((checked r a).get 27) ((checked r a).get 26) = false := by
    change (r.get 27).ult 4 = false
    rw [BitVec.ult,decide_eq_false_iff_not]
    exact Nat.not_lt.mpr lo
  rw [eq,applyWord_eq,ptr,load (op := .lbu) (d := 10) (rs := 10) (k := 0)
    addr rfl mark.legal mark.read (by decide),Option.bind_some]
  change suffixRun processorCount_at86 2 b.ram ((rv_pc% KA.processorCount [88]),⟨checked r a,m⟩) = _
  rw [tail,branch (pc := (rv_pc% KA.processorCount [88])) (k := 8) ok]
  rfl

theorem invoke (h : Live r i) (ptr : r.get 20 = a) (m : Memory) (bank : RamBank) :
    program.run bank (rv_pc% KA.processorCount [89]) ⟨checked r a,m⟩ 4 =
      some (KA.memcmp,⟨matched r a,m⟩) := by
  let q := (((r.set 24 64).set 25 3).set 9 key).set 20 a
  have eq : program.run bank (rv_pc% KA.processorCount [89]) ⟨checked q a,m⟩ 4 =
      let s := (((checked q a).set 12 3).set 10 (applyWord (· + ·) 0#64 a)).set 11 key
      some (KA.memcmp,⟨(s.set 1 (PcRel.upper (rv_next% comparePC [3]) KA.memcmp)).set 1 (rv_pc% KA.processorCount [98]),m⟩) := by
    unfold q
    kernel_rfl
  unfold q at eq
  rw [set_known _ _ _ h.marker,set_known _ _ _ h.three,set_known _ _ _ h.cpu,set_known _ _ _ ptr,
    applyWord_eq,BitVec.zero_add] at eq
  exact eq

theorem liveStarted (h : Live r i) (a len : PAddr) : Live (marked (started r a len)) i :=
  ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩

theorem prefixKey (h : Live r i) (ptr : r.get 20 = a) (mark : Byte b m (a+3) 64)
    {len : PAddr} (lo : 3 < len.toNat) :
    let s := marked (started r a len)
    program.run b.ram markerPC ⟨s,m⟩ 6 = some (KA.memcmp,⟨matched s a,m⟩) := by
  let s := marked (started r a len)
  have neg : s.get 10 = 0xfffffffffffffffd := by
    change 0#64 + 0xffffffffffffffff + 0xffffffffffffffff + 0xffffffffffffffff = _
    decide +kernel
  exact first (index (r := s) neg rfl lo _ _)
    (first (confirm (r := s) ptr mark lo) (invoke (liveStarted h a len) ptr _ _))

end M0.Runtime.Allocation.Processors.Name
