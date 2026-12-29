import M0.Code.Advance
import M0.Runtime.Allocation.CountFirst

/-! The two comparisons against "cpu" both use the linked memcmp.
Check the exact three input bytes on both sides without fixing their
positions inside the device tree. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

structure Byte (b : BootConfig) (m : Memory) (a : PAddr) (x : BitVec 8) : Prop where
  legal : Early.legal a 1 b.ram = true
  read : Word m (physical a) 1 x

structure Cpu (b : BootConfig) (m : Memory) (a : PAddr) : Prop where
  c : Byte b m a 99
  p : Byte b m (a+1) 112
  u : Byte b m (a+2) 117

namespace Compare

def pc := rv_pc% KA.memcmp [1]
def stepPC := rv_pc% KA.memcmp [4]
def endPC := rv_pc% KA.memcmp [8]
def diffPC := rv_pc% KA.memcmp [10]
def loaded (r : RegMap) (x y : BitVec 8) := (r.set 13 (Load.lbu.extend x)).set 14 (Load.lbu.extend y)
def both (r : RegMap) (x : BitVec 8) := loaded r x x
def update (r : RegMap) (x : BitVec 8) (z : PAddr) :=
  (((both r x).set 12 z).set 11 (r.get 11 + 1)).set 10 (r.get 10 + 1)

variable {b : BootConfig} {r : RegMap} {m : Memory} {x : BitVec 8}

theorem loadPair {y : BitVec 8} (l : Byte b m (r.get 10) x) (k : Byte b m (r.get 11) y)
    (different : Bool) (test : bcond .BNE (Load.lbu.extend x) (Load.lbu.extend y) = different) :
    program.step b.ram pc ⟨r,m⟩ =
      some ((if different then diffPC else stepPC),⟨loaded r x y,m⟩) := by
  have eq : program.step b.ram pc ⟨r,m⟩ =
      (Act.run pc (rv_next% pc [1]) ⟨r,m⟩ (.load .lbu 13 10 0) b.ram).bind
        (suffixRun memcmp_at1 1 b.ram) := by kernel_rfl
  let s := r.set 13 (Load.lbu.extend x)
  have rest : suffixRun memcmp_at1 1 b.ram ((rv_next% pc [1]),⟨s,m⟩) =
      (Act.run (rv_next% pc [1]) (rv_next% pc [2]) ⟨s,m⟩ (.load .lbu 14 11 0) b.ram).bind
        (suffixRun memcmp_at1 2 b.ram) := by kernel_rfl
  have tail : suffixRun memcmp_at1 2 b.ram ((rv_next% pc [2]),⟨loaded r x y,m⟩) =
      (Act.run (rv_next% pc [2]) stepPC ⟨loaded r x y,m⟩ (.core (.simple (.branch .BNE 13 14 16))) b.ram).bind
        (suffixRun memcmp_at1 3 b.ram) := by kernel_rfl
  change bcond .BNE ((loaded r x y).get 13) ((loaded r x y).get 14) = different at test
  have addr (a : PAddr) : a + BitVec.signExtend 64 (0#12) = a := BitVec.add_zero _
  rw [eq,load (r := r) (op := .lbu) (d := 13) (rs := 10) (k := 0)
    (addr _) rfl l.legal l.read (by decide),Option.bind_some]
  change suffixRun memcmp_at1 1 b.ram ((rv_next% pc [1]),⟨s,m⟩) = _
  rw [rest,load (r := s) (op := .lbu) (d := 14) (rs := 11) (k := 0)
    (addr (r.get 11)) rfl k.legal k.read (by decide),Option.bind_some]
  change suffixRun memcmp_at1 2 b.ram ((rv_next% pc [2]),⟨loaded r x y,m⟩) = _
  cases different
  · rw [tail,branch (pc := (rv_next% pc [2])) (k := 16) test]
    rfl
  rw [tail,branchTaken (pc := (rv_next% pc [2])) (k := 16) (dest := diffPC) test]
  rfl

theorem pair (l : Byte b m (r.get 10) x) (k : Byte b m (r.get 11) x) :
    program.step b.ram pc ⟨r,m⟩ = some (stepPC,⟨both r x,m⟩) :=
  loadPair l k false (by simp [bcond])

def nextPC (z : PAddr) := if z != 0 then pc else endPC

private theorem again (r : RegMap) (m : Memory) (bank : RamBank) :
    Act.run (rv_next% stepPC [3]) endPC ⟨r,m⟩ (.core (.simple (.branch .BNE 12 0 0x1fee))) bank =
      some (nextPC (r.get 12),⟨r,m⟩) := by
  simp only [Act.run,Action.compute,computeSimple]
  rw [ite_eq_left (by decide +kernel),withWord_eq,withWord_eq]
  rfl

theorem step (l : Byte b m (r.get 10) x) (k : Byte b m (r.get 11) x)
    {z : PAddr} (dec : r.get 12 + 0xffffffffffffffff = z) :
    program.run b.ram pc ⟨r,m⟩ 2 = some (nextPC z,⟨update r x z,m⟩) := by
  have eq : program.step b.ram stepPC ⟨both r x,m⟩ =
      (Act.run (rv_next% stepPC [3]) endPC
        ⟨(((both r x).set 12 (applyWord (· + ·) (r.get 12) 0xffffffffffffffff)).set 11
          (applyWord (· + ·) (r.get 11) 1)).set 10 (applyWord (· + ·) (r.get 10) 1),m⟩
        (.core (.simple (.branch .BNE 12 0 0x1fee))) b.ram).bind (suffixRun memcmp_at4 4 b.ram) := by
    kernel_rfl
  refine first (pair l k) ?_
  rw [Replay.Program.run,eq,applyWord_eq,applyWord_eq,applyWord_eq,dec,again,Option.bind_some]
  rfl

def matched (r : RegMap) := (update (update (update r 99 2) 112 1) 117 0).set 10 0

theorem keeps (r : RegMap) : Keeps r (matched r) := by
  intro i hi
  have diff (k : Reg) (hk : k.toNat = 0 ∨ 10 ≤ k.toNat ∧ k.toNat < 18) : i ≠ k :=
    by intro e; subst i; omega
  simp only [matched,update,both,loaded,RegMap.get,RegMap.set]
  repeat' rw [ite_eq_right (diff _ (by decide +kernel))]

theorem cpu (len : r.get 12 = 3) (l : Cpu b m (r.get 10)) (k : Cpu b m (r.get 11)) :
    program.run b.ram KA.memcmp ⟨r,m⟩ 8 = some (jumpPc (r.get 1),⟨matched r,m⟩) := by
  have eq : program.step b.ram KA.memcmp ⟨r.set 12 3,m⟩ = some (pc,⟨r.set 12 3,m⟩) := by
    kernel_rfl
  rw [set_known _ _ _ len] at eq
  have c := step l.c k.c (z := 2) (by rw [len]; decide +kernel)
  have p := step (r := update r 99 2) l.p k.p (z := 1)
    (by change 2#64 + 0xffffffffffffffff = 1; decide +kernel)
  let t := update (update r 99 2) 112 1
  have a : t.get 10 = r.get 10 + 2 := BitVec.add_assoc _ _ _
  have d : t.get 11 = r.get 11 + 2 := BitVec.add_assoc _ _ _
  have u := step (r := t) (show Byte b m (t.get 10) 117 by rw [a]; exact l.u)
    (show Byte b m (t.get 11) 117 by rw [d]; exact k.u) (z := 0)
    (by change 1#64 + 0xffffffffffffffff = 0; decide +kernel)
  have exit : program.step b.ram endPC ⟨update t 117 0,m⟩ =
      some (withWord (r.get 1) (fun x => jumpPc (x + 0#64)),⟨matched r,m⟩) := by
    unfold t
    kernel_rfl
  rw [withWord_eq,BitVec.add_zero] at exit
  exact first eq (transfer c (transfer p (transfer u (first (k := 0) exit rfl))))

end Compare
end M0.Runtime.Allocation.Processors
