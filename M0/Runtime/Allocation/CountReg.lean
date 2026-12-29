import M0.Code.Advance
import M0.Runtime.Allocation.PackResult

/-! The reg property can have one or two big-endian cells. The ELF
branches on its byte count before loading the payload. The counting
routine consumes the Some discriminant only. ID bounds are checked
separately when decoding the boot resources. -/

namespace M0.Runtime.Allocation.Processors.Cell
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def startPC := rv_pc% KA.processorCount [158]
def ret := rv_pc% KA.processorCount [163]
def ptr := sp+0x1a8
def pa := KA.highPA ptr
def readPC (n : Nat) := KA.nodeUsize + (if n = 8 then 0x54 else 0x10)

def checks (n : Nat) := if n = 8 then 1 else 2

structure Data (b : BootConfig) (m : Memory) (a : PAddr) (n : Nat) : Prop where
  name : ∃ n, Word m pa 8 n ∧ n ≠ 0
  ptr : Word m (pa+16) 8 a
  len : Word m (pa+24) 8 (BitVec.ofNat 64 n)
  width : n = 4 ∨ n = 8
  bytes : ∀ j, j < n → ∃ x, Byte b m (a+BitVec.ofNat 64 j) x

variable {n : Nat} {b : BootConfig} {r : RegMap} {m : Memory} {i : Nat} {a : PAddr}

def args (r : RegMap) := ((r.set 10 ptr).set 1 (PcRel.upper (rv_next% startPC [3]) KA.nodeUsize)).set 1 ret

theorem call {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (data : Data b m a n) :
    ∃ q, program.run b.ram startPC ⟨r,m⟩ 2 = some (KA.nodeUsize,⟨q,m⟩) ∧
      Live q i ∧ q.get 1 = ret ∧ q.get 10 = ptr := by
  obtain ⟨n,w,nz⟩ := data.name
  have eq : program.step b.ram startPC ⟨r,m⟩ =
      (Act.run startPC (rv_next% startPC [1]) ⟨r,m⟩
        (.load .ld 10 2 0x1a8) b.ram).bind (suffixRun processorCount_at158 1 b.ram) := by kernel_rfl
  have rest : suffixRun processorCount_at158 1 b.ram ((rv_next% startPC [1]),⟨r.set 10 n,m⟩) =
      (Act.run (rv_next% startPC [1]) (rv_next% startPC [2]) ⟨r.set 10 n,m⟩
        (.core (.simple (.branch .BEQ 10 0 0x1eba))) b.ram).bind (suffixRun processorCount_at158 2 b.ram) := by
    kernel_rfl
  have test : MachCSL.bcond .BEQ ((r.set 10 n).get 10) ((r.set 10 n).get 0) = false :=
    beq_eq_false_iff_ne.mpr nz
  have head : program.step b.ram startPC ⟨r,m⟩ = some ((rv_next% startPC [2]),⟨r.set 10 n,m⟩) := by
    rw [eq,load (op := .ld) (r := r) (d := 10) (rs := 2) (k := 0x1a8)
      (va := ptr) (a := pa) (by rw [h.stack]; rfl) rfl (p.legal ptr 8) w (by decide),Option.bind_some]
    change suffixRun processorCount_at158 1 b.ram ((rv_next% startPC [1]),⟨r.set 10 n,m⟩) = _
    rw [rest,branch (pc := (rv_next% startPC [1])) (k := 0x1eba) test]
    rfl
  have enter (q : RegMap) (sp' : q.get 2 = sp) :
      program.step b.ram (rv_next% startPC [2]) ⟨q,m⟩ = some (KA.nodeUsize,⟨args q,m⟩) := by
    have e : program.step b.ram (rv_next% startPC [2]) ⟨q.set 2 sp,m⟩ =
        some (KA.nodeUsize,⟨args (q.set 2 sp),m⟩) := by kernel_rfl
    rwa [set_known _ _ _ sp'] at e
  exact ⟨_,first head (first (k := 0) (enter (r.set 10 n) h.stack) rfl),
    ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,rfl,rfl⟩

def checked (r : RegMap) (a : PAddr) (n : Nat) :=
  let q := ((r.set 11 (BitVec.ofNat 64 n)).set 10 a).set 12 8
  if n = 8 then q else q.set 12 4

theorem size {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (data : Data b m a n) (arg : r.get 10 = ptr) :
    program.run b.ram KA.nodeUsize ⟨r,m⟩ (checks n) = some (readPC n,⟨checked r a n,m⟩) ∧
      Live (checked r a n) i ∧ (checked r a n).get 1 = r.get 1 ∧ (checked r a n).get 10 = a := by
  have eq : program.step b.ram KA.nodeUsize ⟨r,m⟩ =
      (Act.run KA.nodeUsize (rv_pc% KA.nodeUsize [1]) ⟨r,m⟩
        (.load .ld 11 10 24) b.ram).bind (suffixRun nodeUsize_at0 1 b.ram) := by kernel_rfl
  have rest : suffixRun nodeUsize_at0 1 b.ram ((rv_pc% KA.nodeUsize [1]),⟨r.set 11 (BitVec.ofNat 64 n),m⟩) =
      (Act.run (rv_pc% KA.nodeUsize [1]) (rv_pc% KA.nodeUsize [2]) ⟨r.set 11 (BitVec.ofNat 64 n),m⟩
        (.load .ld 10 10 16) b.ram).bind (suffixRun nodeUsize_at0 2 b.ram) := by kernel_rfl
  constructor
  case right =>
    rcases data.width with rfl | rfl <;>
      exact ⟨⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,rfl,rfl⟩
  have steps : checks n = (if n = 8 then 0 else 1) + 1 := by rcases data.width with rfl | rfl <;> rfl
  rw [steps,Replay.Program.run,eq,load (op := .ld) (r := r) (d := 11) (rs := 10) (k := 24)
    (va := ptr+24) (a := pa+24) (by rw [arg]; rfl) rfl (p.legal (ptr+24) 8) data.len
    (by decide),Option.bind_some]
  change (suffixRun nodeUsize_at0 1 b.ram ((rv_pc% KA.nodeUsize [1]),⟨r.set 11 (BitVec.ofNat 64 n),m⟩)).bind _ = _
  have st : (r.set 11 (BitVec.ofNat 64 n)).get 10 = ptr := arg
  rw [rest,load (op := .ld) (r := r.set 11 (BitVec.ofNat 64 n)) (d := 10) (rs := 10) (k := 16)
    (va := ptr+16) (a := pa+16) (by rw [st]; rfl) rfl (p.legal (ptr+16) 8) data.ptr
    (by decide),Option.bind_some]
  rcases data.width with rfl | rfl <;> rfl

end M0.Runtime.Allocation.Processors.Cell
