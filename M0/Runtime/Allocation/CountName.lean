import M0.Code.Advance
import M0.Runtime.Allocation.CountCompare

/-! Start the short-name scan in count_processors. The compiled search
uses a byte loop for names of at most 15 bytes. -/

namespace M0.Runtime.Allocation.Processors.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def lengthPA := KA.highPA (sp+0xe8)
def scanPC := rv_pc% KA.processorCount [67]
def markerPC := rv_pc% KA.processorCount [82]
def comparePC := rv_pc% KA.processorCount [93]
def buildPC := rv_pc% KA.processorCount [100]

def sized (r : RegMap) (len : PAddr) :=
  ((r.set 26 0).set 27 len).set 19 (0-len)
def prepared (r : RegMap) (a len : PAddr) :=
  ((sized r len).set 12 len).set 11 a
def started (r : RegMap) (a len : PAddr) :=
  ((prepared r a len).set 10 0).set 12 (0-len)

variable {b : BootConfig} {r : RegMap} {m : Memory} {a len : PAddr} {i : Nat}

theorem readLength {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (h : Word m lengthPA 8 len) :
    program.step b.ram nodePC ⟨r,m⟩ =
      some ((rv_pc% KA.processorCount [61]),⟨sized r len,m⟩) := by
  have eq : program.step b.ram nodePC ⟨r,m⟩ =
      (Act.run (rv_next% nodePC [1]) (rv_next% nodePC [2]) ⟨r.set 26 0,m⟩ (.load .ld 27 2 0xe8) b.ram).bind
        (suffixRun processorCount_at56 2 b.ram) := by kernel_rfl
  have st : (r.set 26 0).get 2 = sp := hs
  have tail : suffixRun processorCount_at56 2 b.ram ((rv_next% nodePC [2]),⟨(r.set 26 0).set 27 len,m⟩) =
      some ((rv_pc% KA.processorCount [61]),
        ⟨((r.set 26 0).set 27 len).set 19 (applyWord (· - ·) 0#64 len),m⟩) := by kernel_rfl
  rw [eq,load (op := .ld) (r := r.set 26 0) (d := 27) (rs := 2) (k := 0xe8)
    (va := sp+0xe8) (a := lengthPA) (by rw [st]; rfl) (by rfl)
    (p.legal (sp+0xe8) 8) h (by decide),Option.bind_some]
  rw [applyWord_eq] at tail
  exact tail

theorem short (h : Live r i) (ptr : r.get 20 = a) (hi : len.toNat ≤ 15) (bank : RamBank) (m : Memory) :
    program.step bank (rv_pc% KA.processorCount [61]) ⟨sized r len,m⟩ =
      some ((rv_pc% KA.processorCount [64]),⟨prepared r a len,m⟩) := by
  have eq : program.step bank (rv_pc% KA.processorCount [61]) ⟨sized r len,m⟩ =
      (Act.run (rv_pc% KA.processorCount [63]) (rv_pc% KA.processorCount [64])
        ⟨((sized r len).set 12 (applyWord (· - ·) len 0#64)).set 11
          (applyWord (· + ·) (r.get 20) 0#64),m⟩
        (.core (.simple (.branch .BLTU 23 12 0x20))) bank).bind (suffixRun processorCount_at61 3 bank) := by
    kernel_rfl
  have test : MachCSL.bcond .BLTU ((prepared r a len).get 23) ((prepared r a len).get 12) = false := by
    change (r.get 23).ult len = false
    rw [h.threshold,BitVec.ult,decide_eq_false_iff_not]
    exact Nat.not_lt.mpr hi
  unfold prepared at test
  rw [eq,applyWord_eq,applyWord_eq,BitVec.sub_zero,BitVec.add_zero,ptr,
    branch (pc := (rv_pc% KA.processorCount [63])) (k := 0x20) test]
  rfl

theorem beginScan (nz : len ≠ 0) (a : PAddr) (r : RegMap) (m : Memory) (bank : RamBank) :
    program.run bank (rv_pc% KA.processorCount [64]) ⟨prepared r a len,m⟩ 2 =
      some (scanPC,⟨started r a len,m⟩) := by
  have eq : program.step bank (rv_pc% KA.processorCount [64]) ⟨prepared r a len,m⟩ =
      (Act.run (rv_pc% KA.processorCount [64]) (rv_pc% KA.processorCount [65]) ⟨prepared r a len,m⟩
        (.core (.simple (.branch .BEQ 27 26 0x5a))) bank).bind (suffixRun processorCount_at64 1 bank) := by
    kernel_rfl
  have test : MachCSL.bcond .BEQ ((prepared r a len).get 27) ((prepared r a len).get 26) = false :=
    beq_eq_false_iff_ne.mpr nz
  rw [branch (pc := (rv_pc% KA.processorCount [64])) (k := 0x5a) test] at eq
  have mid : program.step bank (rv_pc% KA.processorCount [64]) ⟨prepared r a len,m⟩ =
      some ((rv_pc% KA.processorCount [65]),⟨prepared r a len,m⟩) := eq.trans (by rfl)
  have tail : program.step bank (rv_pc% KA.processorCount [65]) ⟨prepared r a len,m⟩ =
      some (scanPC,⟨((prepared r a len).set 10 0).set 12
        (applyWord (· + ·) (0#64-len) 0#64),m⟩) := by kernel_rfl
  rw [applyWord_eq,BitVec.add_zero] at tail
  exact first mid (first (k := 0) tail rfl)

theorem enter {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (ptr : r.get 20 = a) (word : Word m lengthPA 8 len)
    (lo : 0 < len.toNat) (hi : len.toNat ≤ 15) :
    program.run b.ram nodePC ⟨r,m⟩ 4 = some (scanPC,⟨started r a len,m⟩) := by
  have nz : len ≠ 0 := by intro e; subst len; contradiction
  exact first (readLength p h.stack word) (first (short h ptr hi _ _) (beginScan nz _ _ _ _))

end M0.Runtime.Allocation.Processors.Name
