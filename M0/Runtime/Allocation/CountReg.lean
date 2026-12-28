import M0.Runtime.Allocation.PackResult

/-! The reg property in the accepted DTB format is one big-endian
32-bit cell. The counting routine checks only the Some discriminant.
The payload bytes can take arbitrary values. -/

namespace M0.Runtime.Allocation.Processors.Cell
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def startPC := KA.processorCount + 0x1e4
def ret := KA.processorCount + 0x1f4
def ptr := sp+0x1a8
def pa := KA.highPA ptr
def readPC := KA.nodeUsize + 0x10

structure Data (b : BootConfig) (m : Memory) (a : PAddr) : Prop where
  name : ∃ n, Word m pa 8 n ∧ n ≠ 0
  ptr : Word m (pa+16) 8 a
  len : Word m (pa+24) 8 4
  zero : ∃ x, Byte b m a x
  one : ∃ x, Byte b m (a+1) x
  two : ∃ x, Byte b m (a+2) x
  three : ∃ x, Byte b m (a+3) x

variable {b : BootConfig} {r : RegMap} {m : Memory} {i : Nat} {a : PAddr}

def args (r : RegMap) := ((r.set 10 ptr).set 1 (startPC+8+0x13000)).set 1 ret

theorem call {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (data : Data b m a) :
    ∃ q, program.run b.ram startPC ⟨r,m⟩ 2 = some (KA.nodeUsize,⟨q,m⟩) ∧
      Live q i ∧ q.get 1 = ret ∧ q.get 10 = ptr := by
  obtain ⟨n,w,nz⟩ := data.name
  have eq : program.step b.ram startPC ⟨r,m⟩ =
      (Act.run startPC (startPC+2) ⟨r,m⟩
        (.load .ld 10 2 0x1a8) b.ram).bind (suffixRun b193 1 b.ram) := by kernel_rfl
  have rest : suffixRun b193 1 b.ram (startPC+2,⟨r.set 10 n,m⟩) =
      (Act.run (startPC+2) (startPC+6) ⟨r.set 10 n,m⟩
        (.core (.simple (.branch .BEQ 10 0 0x1eba))) b.ram).bind (suffixRun b193 2 b.ram) := by
    kernel_rfl
  have test : MachCSL.bcond .BEQ ((r.set 10 n).get 10) ((r.set 10 n).get 0) = false :=
    beq_eq_false_iff_ne.mpr nz
  have head : program.step b.ram startPC ⟨r,m⟩ = some (startPC+6,⟨r.set 10 n,m⟩) := by
    rw [eq,load (op := .ld) (r := r) (d := 10) (rs := 2) (k := 0x1a8)
      (va := ptr) (a := pa) (by rw [h.stack]; rfl) rfl (p.legal ptr 8) w (by decide),Option.bind_some]
    change suffixRun b193 1 b.ram (startPC+2,⟨r.set 10 n,m⟩) = _
    rw [rest,branch (pc := startPC+2) (k := 0x1eba) test]
    rfl
  have enter (q : RegMap) (sp' : q.get 2 = sp) :
      program.step b.ram (startPC+6) ⟨q,m⟩ = some (KA.nodeUsize,⟨args q,m⟩) := by
    have e : program.step b.ram (startPC+6) ⟨q.set 2 sp,m⟩ =
        some (KA.nodeUsize,⟨args (q.set 2 sp),m⟩) := by kernel_rfl
    rwa [set_known _ _ _ sp'] at e
  exact ⟨_,first head (first (k := 0) (enter (r.set 10 n) h.stack) rfl),
    ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,rfl,rfl⟩

def checked (r : RegMap) (a : PAddr) := (((r.set 11 4).set 10 a).set 12 8).set 12 4

theorem size {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (data : Data b m a) (arg : r.get 10 = ptr) :
    program.run b.ram KA.nodeUsize ⟨r,m⟩ 2 = some (readPC,⟨checked r a,m⟩) ∧
      Live (checked r a) i := by
  have eq : program.step b.ram KA.nodeUsize ⟨r,m⟩ =
      (Act.run KA.nodeUsize (KA.nodeUsize+2) ⟨r,m⟩
        (.load .ld 11 10 24) b.ram).bind (suffixRun b433 1 b.ram) := by kernel_rfl
  have rest : suffixRun b433 1 b.ram (KA.nodeUsize+2,⟨r.set 11 4,m⟩) =
      (Act.run (KA.nodeUsize+2) (KA.nodeUsize+4) ⟨r.set 11 4,m⟩
        (.load .ld 10 10 16) b.ram).bind (suffixRun b433 2 b.ram) := by kernel_rfl
  refine ⟨?_,h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
  rw [Replay.Program.run,eq,load (op := .ld) (r := r) (d := 11) (rs := 10) (k := 24)
    (va := ptr+24) (a := pa+24) (by rw [arg]; rfl) rfl (p.legal (ptr+24) 8) data.len
    (by decide),Option.bind_some]
  change (suffixRun b433 1 b.ram (KA.nodeUsize+2,⟨r.set 11 4,m⟩)).bind _ = _
  have st : (r.set 11 4).get 10 = ptr := arg
  rw [rest,load (op := .ld) (r := r.set 11 4) (d := 10) (rs := 10) (k := 16)
    (va := ptr+16) (a := pa+16) (by rw [st]; rfl) rfl (p.legal (ptr+16) 8) data.ptr
    (by decide),Option.bind_some]
  rfl

end M0.Runtime.Allocation.Processors.Cell
