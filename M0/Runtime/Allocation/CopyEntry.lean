import M0.Runtime.Allocation.CopyLoop

/-! The memcpy trampoline and the length and alignment tests. Although
the AP destination is not in the same mapping as the linked source, its
alignment and the nonwrapping end pointer force the doubleword path. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

structure CopyArgs (d : PAddr) (r : RegMap) : Prop where
  link : r.get 1 = copyLink
  sp : r.get 2 = callerSP
  dest : r.get 10 = direct d
  src : r.get 11 = KA.cpuLocal
  len : r.get 12 = 4096

namespace CopyEntry

def entry (d : PAddr) (r : RegMap) :=
  ((((r.set 1 copyLink).set 2 callerSP).set 10 (direct d)).set 11 KA.cpuLocal).set 12 4096

def pushed (d : PAddr) (r : RegMap) :=
  (((entry d r).set 6 KA.memcpy).set 2 (callerSP - 16)).set 13 16

def aligned (d : PAddr) (r : RegMap) :=
  (((pushed d r).set 13 (0 - direct d)).set 13 0).set 14 (direct d)

def pointers (d : PAddr) (r : RegMap) :=
  let v := ((aligned d r).set 11 KA.cpuLocal).set 12 4096
  ((v.set 15 4096).set 16 0).set 13 (endPtr d)

def start (d : PAddr) (r : RegMap) := (pointers d r).set 16 KA.cpuLocal

variable {d : PAddr} {b : BootConfig} {r : RegMap}

theorem setup (d : PAddr) (bank : RamBank) (r : RegMap) (m : Memory) :
    program.run bank KA.memcpy ⟨entry d r,m⟩ 2 =
      some ((rv_pc% KA.memcpyImpl [3]), ⟨pushed d r,m⟩) := by kernel_rfl

theorem check (q : Page b d) (r : RegMap) (m : Memory) :
    program.step b.ram (rv_pc% KA.memcpyImpl [3]) ⟨pushed d r,m⟩ =
      some ((rv_pc% KA.memcpyImpl [16]), ⟨aligned d r,m⟩) := by
  let neg := applyWord (· - ·) 0 (direct d)
  let bits := applyWord (· &&& ·) neg 7
  let addr := applyWord (· + ·) (direct d) bits
  have eq : program.step b.ram (rv_pc% KA.memcpyImpl [3]) ⟨pushed d r,m⟩ =
      (Act.run (rv_pc% KA.memcpyImpl [6]) (rv_pc% KA.memcpyImpl [7])
        ⟨(((pushed d r).set 13 neg).set 13 bits).set 14 addr,m⟩
        (.core (.simple (.branch .BGEU 10 14 0x1a))) b.ram).bind (suffixRun memcpyImpl_at3 4 b.ram) := by
    unfold addr bits neg
    kernel_rfl
  have hz : bits = 0 := by
    unfold bits neg
    rw [applyWord_eq, applyWord_eq]
    exact Copy.negBits q.directAligned
  have he : addr = direct d := by
    unfold addr
    rw [applyWord_eq, hz]
    exact BitVec.add_zero _
  rw [he, hz] at eq
  unfold neg at eq
  rw [applyWord_eq] at eq
  have branch : Act.run (rv_pc% KA.memcpyImpl [6]) (rv_pc% KA.memcpyImpl [7])
      ⟨aligned d r,m⟩ (.core (.simple (.branch .BGEU 10 14 0x1a))) b.ram =
      some ((rv_pc% KA.memcpyImpl [16]), ⟨aligned d r,m⟩) := by
    simp only [Act.run, Action.compute, computeSimple]
    rw [ite_eq_left (by decide +kernel), withWord_eq, withWord_eq]
    have test : bcond .BGEU ((aligned d r).get 10) ((aligned d r).get 14) = true := by
      change (!(direct d).ult (direct d)) = true
      simp [BitVec.ult]
    rw [test]
    rfl
  unfold aligned at branch
  rw [branch] at eq
  exact eq

theorem advance (d : PAddr) (bank : RamBank) (r : RegMap) (m : Memory) :
    program.step bank (rv_pc% KA.memcpyImpl [16]) ⟨aligned d r,m⟩ =
      some ((rv_pc% KA.memcpyImpl [44]), ⟨pointers d r,m⟩) := by
  have eq : program.step bank (rv_pc% KA.memcpyImpl [16]) ⟨aligned d r,m⟩ =
      some ((rv_pc% KA.memcpyImpl [44]),
        ⟨((((((aligned d r).set 11 KA.cpuLocal).set 12 4096).set 15 4096).set 16 0).set 13
          (applyWord (· + ·) (direct d) 4096)),m⟩) := by kernel_rfl
  rw [eq, applyWord_eq]
  rfl

theorem bound (q : Page b d) (r : RegMap) (m : Memory) :
    program.step b.ram (rv_pc% KA.memcpyImpl [44]) ⟨pointers d r,m⟩ =
      some ((rv_pc% KA.memcpyImpl [45]), ⟨pointers d r,m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.memcpyImpl [44]) ⟨pointers d r,m⟩ =
      (Act.run (rv_pc% KA.memcpyImpl [44]) (rv_pc% KA.memcpyImpl [45]) ⟨pointers d r,m⟩
        (.core (.simple (.branch .BGEU 14 13 0xd6))) b.ram).bind (suffixRun memcpyImpl_at44 1 b.ram) :=
    by kernel_rfl
  have ok : bcond .BGEU ((pointers d r).get 14) ((pointers d r).get 13) = false := by
    change (!(direct d).ult (endPtr d)) = false
    have hb := q.beforeEnd (i := 0) (by decide)
    rw [show wordAt (direct d) 0 = direct d by simp [wordAt]] at hb
    rw [hb]
    rfl
  rw [eq, branch (pc := (rv_pc% KA.memcpyImpl [44])) (k := 0xd6) ok]
  rfl

theorem beginLoop (d : PAddr) (bank : RamBank) (r : RegMap) (m : Memory) :
    program.step bank (rv_pc% KA.memcpyImpl [45]) ⟨pointers d r,m⟩ =
      some (copyPC, ⟨start d r,m⟩) := by kernel_rfl

theorem prepared (r : RegMap) (d : PAddr) : CopyRegs d 0 (start d r) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,?_⟩
  · change direct d = wordAt (direct d) 0
    simp [wordAt]
  · change KA.cpuLocal = wordAt KA.cpuLocal 0
    simp [wordAt]

theorem keeps (r : RegMap) (d : PAddr) : Keeps r (start d r) := by
  intro i hi
  have diff (k : Reg) (hk : k.toNat < 3 ∨ k.toNat = 6 ∨ 10 ≤ k.toNat ∧ k.toNat < 18) :
      i ≠ k := by intro e; subst i; omega
  simp only [start, pointers, aligned, pushed, entry, RegMap.get, RegMap.set]
  repeat' rw [ite_eq_right (diff _ (by decide +kernel))]

theorem run (q : Page b d) (a : CopyArgs d r) (m : Memory) :
    program.run b.ram KA.memcpy ⟨r,m⟩ 6 = some (copyPC, ⟨start d r,m⟩) := by
  have h := setup d b.ram r m
  unfold entry at h
  rw [set_known _ _ _ a.link, set_known _ _ _ a.sp, set_known _ _ _ a.dest,
    set_known _ _ _ a.src, set_known _ _ _ a.len] at h
  exact transfer (n := 2) (k := 4) h
    (first (check q r m) (first (advance _ _ _ _) (first (bound q r m)
      (first (beginLoop _ _ _ _) rfl))))

end CopyEntry
end M0.Runtime.Allocation
