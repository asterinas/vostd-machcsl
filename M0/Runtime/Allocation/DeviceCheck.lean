import M0.Code.Advance
import M0.Runtime.Allocation.DeviceCall

/-! Validate the pointer and exact length of device_type, compare all
three bytes with "cpu", and pass the "reg" key to cpuProperty. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Device

def okPC := rv_pc% KA.processorCount [146]
def matchPC := rv_pc% KA.processorCount [150]
def regPC := rv_pc% KA.processorCount [152]

def tested (r : RegMap) := (((r.set 11 0).set 12 1).set 11 1).set 11 1

def compare (r : RegMap) :=
  let s := ((tested r).set 12 3).set 11 key
  (s.set 1 (PcRel.upper (rv_next% okPC [2]) KA.memcmp)).set 1 matchPC

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem positiveSignal {x : PAddr} (nz : x ≠ 0) :
    (if (0#64).ult x then (1 : PAddr) else 0) = 1 := by
  have nonzero : x.toNat ≠ 0 := fun he => nz (BitVec.eq_of_toNat_eq he)
  simp [BitVec.ult]
  exact nonzero

theorem widthSignal {x y : PAddr} {same : Bool} (len : (x == y) = same) :
    (if (x-y).ult 1 then (1 : PAddr) else 0) = (if same then 1 else 0) := by
  rw [← len]
  by_cases eq : x = y
  · simp [eq]
  have ne : (x-y).toNat ≠ 0 := by
    intro bad
    have same : x-y = 0 := BitVec.eq_of_toNat_eq bad
    have restored := BitVec.sub_add_cancel x y
    rw [same] at restored
    exact eq (by simpa using restored.symm)
  have neg : (x-y).ult 1 = false := by
    simp only [BitVec.ult,decide_eq_false_iff_not]
    change ¬ (x-y).toNat < 1
    omega
  rw [beq_eq_false_iff_ne.mpr eq,neg]

def checkedWidth (r : RegMap) (same : Bool) :=
  let x : PAddr := if same then 1 else 0
  (((r.set 11 (r.get 11 - 3)).set 12 1).set 11 x).set 11 x

theorem checkWidth (h : Live r i) (nz : r.get 10 ≠ 0)
    {same : Bool} (len : (r.get 11 == 3) = same) (bank : RamBank) (st : Bytes) (m : Memory) :
    program.run bank after (frame r st m) 1 =
      some (if same then okPC else nextPC,frame (checkedWidth r same) st m) ∧
      Live (checkedWidth r same) i := by
  refine ⟨?_,h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
  rw [one Blocks.processorCount_at141]
  simp only [sites,Blocks.processorCount_at141,basic,Option.getD_some]
  rw [core (rv_next% after [1]) 11 (applyWord (· + ·) (r.get 11) (-3)),applyWord_eq,
      ← BitVec.sub_eq_add_neg,core (rv_next% after [2]) 12 (if (0#64).ult (r.get 10) then 1 else 0),
      positiveSignal nz,core (rv_next% after [3]) 11 (if (r.get 11 - 3).ult 1 then 1 else 0),widthSignal len]
  cases same <;> kernel_rfl

theorem check (h : Live r i) (nz : r.get 10 ≠ 0) (len : r.get 11 = 3)
    (bank : RamBank) (st : Bytes) (m : Memory) :
    program.run bank after (frame r st m) 2 = some (KA.memcmp,frame (compare r) st m) ∧
      Live (compare r) i := by
  have first : program.run bank after (frame r st m) 1 = some (okPC,frame (tested r) st m) := by
    have head := (checkWidth h nz (beq_iff_eq.mpr len) bank st m).1
    have eq : checkedWidth r true = tested r := by
      rw [checkedWidth,len]
      rfl
    rw [eq] at head
    exact head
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
  (q.set 1 (PcRel.upper (rv_next% regPC [4]) KA.cpuProperty)).set 1 Cell.startPC

theorem reg {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (k : Word m regPA 8 regName) :
    program.step b.ram regPC ⟨r,m⟩ = some (KA.cpuProperty,⟨regArgs r,m⟩) ∧
      Live (regArgs r) i ∧ Query (regArgs r) sp Cell.ptr regName 3 Cell.startPC := by
  let q (r : RegMap) := ((r.set 10 Cell.ptr).set 11 Pack.ptr).set 13 3
  have e : program.step b.ram regPC ⟨r.set 2 sp,m⟩ =
      (Act.run (rv_next% regPC [3]) (rv_next% regPC [4]) ⟨q (r.set 2 sp),m⟩
        (.load .ld 12 2 0) b.ram).bind (suffixRun Blocks.processorCount_at152 4 b.ram) := by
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
