import M0.Code.Advance
import M0.Layout.HartKeys
import M0.Layout.PcRel
import M0.Runtime.Allocation.CountCopy

/-! The outer counting loop starts with zero. Each accepted node
increments s0 with ADDIW and issues the next iterator call. An absent
next child exits with the accumulated low 32 bits. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

def childPA := KA.highPA (sp+0xe0)
def firstPC := rv_pc% KA.processorCount [34]
def nextPC := rv_pc% KA.processorCount [50]
def backPC := rv_pc% KA.processorCount [54]
def nodePC := rv_pc% KA.processorCount [56]
def tallyPC := rv_pc% KA.processorCount [165]

def key := HartKeys.cpu.value
def device := HartKeys.deviceType.value
def regName := HartKeys.regName.value

structure Live (r : RegMap) (i : Nat) : Prop where
  stack : r.get 2 = sp
  gp : bootGP r
  count : BitVec.extractLsb' 0 32 (r.get 8) = BitVec.ofNat 32 i
  cpu : r.get 9 = key
  type : r.get 18 = device
  fromPtr : r.get 21 = sp+0xf0
  toPtr : r.get 22 = sp+0x160
  threshold : r.get 23 = 15
  marker : r.get 24 = 64
  three : r.get 25 = 3

variable {b : BootConfig} {r t : RegMap} {m : Memory} {i : Nat} {a : PAddr}

theorem Live.keep (h : Live r i) (k : Keeps r t) (hs : t.get 2 = r.get 2) : Live t i :=
  ⟨hs.trans h.stack,(k 3 (by decide)).trans h.gp,
    (congrArg (BitVec.extractLsb' 0 32) (k 8 (by decide))).trans h.count,
    (k 9 (by decide)).trans h.cpu,(k 18 (by decide)).trans h.type,
    (k 21 (by decide)).trans h.fromPtr,(k 22 (by decide)).trans h.toPtr,
    (k 23 (by decide)).trans h.threshold,(k 24 (by decide)).trans h.marker,
    (k 25 (by decide)).trans h.three⟩

def toChild (r : RegMap) :=
  let s := (r.set 10 (sp+0xe0)).set 11 Buffer.dst
  (s.set 1 (PcRel.upper (rv_next% nextPC [2]) KA.fdtChild)).set 1 backPC

def inc (r : RegMap) :=
  r.set 8 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get 8 + 1#64)))

theorem Live.inc (h : Live r i) : Live (Processors.inc r) (i+1) := by
  refine ⟨h.stack,h.gp,?_,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
  have low (x : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb',Nat.zero_add,BitVec.getLsbD_signExtend,hk,
      show k < 64 by omega,decide_true,ite_true,Bool.true_and]
  change BitVec.extractLsb' 0 32 (BitVec.signExtend 64 _) = _
  rw [low]
  have cnt := congrArg BitVec.toNat h.count
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofNat] at cnt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_add,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem childCall (h : Live r i) (bank : RamBank) (m : Memory) :
    program.step bank nextPC ⟨r,m⟩ = some (KA.fdtChild,⟨toChild r,m⟩) ∧ Live (toChild r) i := by
  have eq : program.step bank nextPC ⟨r.set 2 sp,m⟩ =
      some (KA.fdtChild,⟨toChild (r.set 2 sp),m⟩) := by kernel_rfl
  rw [set_known _ _ _ h.stack] at eq
  exact ⟨eq,h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩

theorem accepted (h : Live r i) (bank : RamBank) (m : Memory) :
    program.run bank tallyPC ⟨r,m⟩ 2 = some (KA.fdtChild,⟨toChild (inc r),m⟩) ∧
      Live (toChild (inc r)) (i+1) := by
  have step : program.step bank tallyPC ⟨r,m⟩ = some (nextPC,⟨inc r,m⟩) := by kernel_rfl
  have call := childCall h.inc bank m
  exact ⟨first step (first (k := 0) call.1 rfl),call.2⟩

def loopDest (a : PAddr) := if a == 0 then finish else nodePC

private theorem seen (r : RegMap) (a : PAddr) (m : Memory) (bank : RamBank) :
    Act.run (rv_next% backPC [1]) nodePC ⟨r.set 20 a,m⟩ (.core (.simple (.branch .BEQ 20 0 0x152))) bank =
      some (loopDest a,⟨r.set 20 a,m⟩) := by
  simp only [Act.run,Action.compute,computeSimple]
  rw [ite_eq_left (by decide +kernel),withWord_eq,withWord_eq]
  rfl

theorem nextChild {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (node : Word m childPA 8 a) :
    program.step b.ram backPC ⟨r,m⟩ = some (loopDest a,⟨r.set 20 a,m⟩) ∧
      Live (r.set 20 a) i := by
  have eq : program.step b.ram backPC ⟨r,m⟩ =
      (Act.run backPC (rv_next% backPC [1]) ⟨r,m⟩
        (.load .ld 20 2 0xe0) b.ram).bind (suffixRun processorCount_at54 1 b.ram) := by kernel_rfl
  have rest : suffixRun processorCount_at54 1 b.ram ((rv_next% backPC [1]),⟨r.set 20 a,m⟩) =
      (Act.run (rv_next% backPC [1]) nodePC ⟨r.set 20 a,m⟩ (.core (.simple (.branch .BEQ 20 0 0x152))) b.ram).bind
        (suffixRun processorCount_at54 2 b.ram) := by kernel_rfl
  refine ⟨?_,h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
  rw [eq,load (op := .ld) (r := r) (d := 20) (rs := 2) (k := 0xe0)
    (va := sp+0xe0) (a := childPA) (by rw [h.stack]; rfl) (by rfl)
    (p.legal (sp+0xe0) 8) node (by decide),Option.bind_some]
  change suffixRun processorCount_at54 1 b.ram ((rv_next% backPC [1]),⟨r.set 20 a,m⟩) = _
  rw [rest,seen,Option.bind_some]
  rfl

end M0.Runtime.Allocation.Processors
