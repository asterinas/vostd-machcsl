import M0.Runtime.Allocation.DeviceCall

/-! Validate the pointer and exact length of device_type, compare all
three bytes with "cpu", and pass the "reg" key to cpuProperty. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Device

def okPC := KA.processorCount+0x1c2
def matchPC := KA.processorCount+0x1ce
def regPC := KA.processorCount+0x1d4

def tested (r : RegMap) := (((r.set 11 0).set 12 1).set 11 1).set 11 1

def compare (r : RegMap) :=
  let s := ((tested r).set 12 3).set 11 key
  (s.set 1 (okPC+4+0x18000)).set 1 matchPC

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem check (h : Live r i) (nz : r.get 10 ≠ 0) (len : r.get 11 = 3)
    (bank : RamBank) (st : Bytes) (m : Memory) :
    program.run bank after (frame r st m) 2 = some (KA.memcmp,frame (compare r) st m) ∧
      Live (compare r) i := by
  have first : program.run bank after (frame r st m) 1 = some (okPC,frame (tested r) st m) := by
    have e : (if (0#64).ult (r.get 10) then (1 : PAddr) else 0) = 1 := by
      have pos : 0 < (r.get 10).toNat := by
        apply Nat.pos_of_ne_zero
        intro bad
        apply nz
        exact BitVec.eq_of_toNat_eq (by simp; omega)
      simp [BitVec.ult]
      exact Nat.ne_of_gt pos
    have s : applyWord (· + ·) (r.get 11) (-3) = 0 := by
      rw [applyWord_eq,len]
      decide +kernel
    rw [one Blocks.b189]
    simp only [sites,Blocks.b189,basic,Option.getD_some]
    rw [core (after+2) 11 (applyWord (· + ·) (r.get 11) (-3)),s,
        core (after+6) 12 (if (0#64).ult (r.get 10) then 1 else 0),e]
    rfl
  have second : program.run bank okPC (frame (tested r) st m) 1 =
      some (KA.memcmp,frame (compare r) st m) := by
    have e : program.run bank okPC (frame (tested (r.set 9 key)) st m) 1 =
        some (KA.memcmp,frame (compare (r.set 9 key)) st m) := by kernel_rfl
    rwa [set_known _ _ _ h.cpu] at e
  exact ⟨transfer first second,h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩

theorem matchKey (h : Live r i) (arg : r.get 11 = key) (len : r.get 12 = 3)
    (link : r.get 1 = matchPC) (data : Cpu b m (r.get 10)) (ro : Cpu b m key) :
    ∃ q, program.run b.ram KA.memcmp ⟨r,m⟩ 9 = some (regPC,⟨q,m⟩) ∧ Live q i := by
  have head := Compare.cpu len data (by rw [arg]; exact ro)
  rw [link,show jumpPc matchPC = matchPC by decide +kernel] at head
  have tail (q : RegMap) : program.step b.ram matchPC ⟨q.set 10 0,m⟩ =
      some (regPC,⟨(q.set 10 0).set 10 0,m⟩) := by kernel_rfl
  have last := tail (Compare.matched r)
  rw [set_known _ _ _ (show (Compare.matched r).get 10 = 0 from rfl)] at last
  exact ⟨_,transfer head (first (k := 0) last rfl),
    h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩

def regArgs (r : RegMap) :=
  let q := (((r.set 10 Cell.ptr).set 11 Pack.ptr).set 13 3).set 12 regName
  (q.set 1 (regPC+8+0x14000)).set 1 Cell.startPC

theorem reg {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (k : Word m regPA 8 regName) :
    program.step b.ram regPC ⟨r,m⟩ = some (KA.cpuProperty,⟨regArgs r,m⟩) ∧
      Live (regArgs r) i ∧ Query (regArgs r) sp Cell.ptr regName 3 Cell.startPC := by
  let q (r : RegMap) := ((r.set 10 Cell.ptr).set 11 Pack.ptr).set 13 3
  have e : program.step b.ram regPC ⟨r.set 2 sp,m⟩ =
      (Act.run (regPC+6) (regPC+8) ⟨q (r.set 2 sp),m⟩
        (.load .ld 12 2 0) b.ram).bind (suffixRun Blocks.b192 4 b.ram) := by
    unfold q
    kernel_rfl
  rw [set_known _ _ _ h.stack] at e
  have eq : (q r).get 2 = sp := h.stack
  refine ⟨?_,⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,
    h.stack,rfl,rfl,rfl,rfl,rfl⟩
  rw [e,load (op := .ld) (r := q r) (d := 12) (rs := 2) (k := 0)
    (va := sp) (a := regPA) (by rw [eq]; rfl) rfl (p.legal sp 8) k (by decide),Option.bind_some]
  rfl

end Device
end M0.Runtime.Allocation.Processors
