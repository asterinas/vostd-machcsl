import M0.Runtime.Allocation.CopyEntry

/-! The linked memcpy consumes exactly one page and returns to the AP
pointer store. No source word is fixed in advance. In particular the last
words depend on the allocator state in this iteration. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

namespace CopyReturn

def finish (d : PAddr) (r : RegMap) :=
  ((r.set 11 (KA.cpuLocal + 4096)).set 12 0).set 14 (endPtr d)

def result (d : PAddr) (r : RegMap) := (finish d r).set 2 callerSP

variable {d : PAddr} {r : RegMap}

theorem jump (bank : RamBank) (s : State) :
    program.step bank copyExit s = some ((rv_pc% KA.memcpyImpl [106]), s) := by kernel_rfl

private def known (d : PAddr) (r : RegMap) :=
  (((r.set 11 KA.cpuLocal).set 12 4096).set 13 (endPtr d)).set 15 4096

private theorem test (d : PAddr) (r : RegMap) (bank : RamBank) (m : Memory) :
    program.step bank (rv_pc% KA.memcpyImpl [106]) ⟨known d r,m⟩ =
      some ((rv_pc% KA.memcpyImpl [116]), ⟨finish d (known d r),m⟩) := by
  let t := ((known d r).set 11 (KA.cpuLocal + 4096)).set 12 0
  have eq : program.step bank (rv_pc% KA.memcpyImpl [106]) ⟨known d r,m⟩ =
      (Act.run (rv_pc% KA.memcpyImpl [109]) (rv_pc% KA.memcpyImpl [110])
        ⟨t.set 14 (applyWord (· + ·) (endPtr d) 0#64),m⟩
        (.core (.simple (.branch .BGEU 13 14 0x14))) bank).bind (suffixRun memcpyImpl_at106 4 bank) := by
    unfold t
    kernel_rfl
  rw [applyWord_eq, BitVec.add_zero] at eq
  have branch : Act.run (rv_pc% KA.memcpyImpl [109]) (rv_pc% KA.memcpyImpl [110])
      ⟨t.set 14 (endPtr d),m⟩ (.core (.simple (.branch .BGEU 13 14 0x14))) bank =
      some ((rv_pc% KA.memcpyImpl [116]), ⟨finish d (known d r),m⟩) := by
    simp only [Act.run, Action.compute, computeSimple]
    rw [ite_eq_left (by decide +kernel), withWord_eq, withWord_eq]
    have hb : bcond .BGEU ((t.set 14 (endPtr d)).get 13) ((t.set 14 (endPtr d)).get 14) = true := by
      change (!(endPtr d).ult (endPtr d)) = true
      simp [BitVec.ult]
    rw [hb]
    rfl
  rw [branch] at eq
  exact eq

theorem check (h : CopyRegs d 512 r) (bank : RamBank) (m : Memory) :
    program.step bank (rv_pc% KA.memcpyImpl [106]) ⟨r,m⟩ =
      some ((rv_pc% KA.memcpyImpl [116]), ⟨finish d r,m⟩) := by
  have eq := test d r bank m
  unfold known at eq
  rw [set_known _ _ _ h.src, set_known _ _ _ h.size, set_known _ _ _ h.last,
    set_known _ _ _ h.bytes] at eq
  exact eq

theorem ret (h : CopyRegs d 512 r) (bank : RamBank) (m : Memory) :
    program.step bank (rv_pc% KA.memcpyImpl [116]) ⟨finish d r,m⟩ =
      some (copyLink, ⟨result d r,m⟩) := by
  have eq : program.step bank (rv_pc% KA.memcpyImpl [116])
      ⟨finish d ((r.set 1 copyLink).set 2 (callerSP - 16)),m⟩ =
      some (copyLink, ⟨result d ((r.set 1 copyLink).set 2 (callerSP - 16)),m⟩) := by
    kernel_rfl
  rw [set_known _ _ _ h.link, set_known _ _ _ h.sp] at eq
  exact eq

theorem run (h : CopyRegs d 512 r) (bank : RamBank) (m : Memory) :
    program.run bank copyExit ⟨r,m⟩ 3 = some (copyLink, ⟨result d r,m⟩) :=
  first (jump _ _) (first (check h _ _) (first (ret h _ _) rfl))

theorem keeps (r : RegMap) (d : PAddr) : Keeps r (result d r) :=
  (((Keeps.write r 11 (KA.cpuLocal + 4096)).trans (Keeps.write _ 12 0)).trans
    (Keeps.write _ 14 (endPtr d))).trans (Keeps.write _ 2 callerSP)

end CopyReturn

theorem copyPage {b : BootConfig} {d : PAddr} {r : RegMap} {m : Memory}
    {allowHigh : Bool} (p : Plan b allowHigh) (q : Page b d) (a : CopyArgs d r)
    (src : Readable m sourcePA) (dest : Readable m d) :
    ∃ t : State, program.run b.ram KA.memcpy ⟨r,m⟩ 521 = some (copyLink,t) ∧
      t.regs.get 2 = callerSP ∧ Keeps r t.regs ∧ Copied m t.mem d 512 := by
  have enter := CopyEntry.run q a m
  obtain ⟨⟨s,u⟩, run, regs, keep, copied⟩ := copyAll p q (CopyEntry.prepared r d) src dest
  have ret := CopyReturn.run regs b.ram u
  exact ⟨⟨CopyReturn.result d s,u⟩, transfer enter (transfer run ret), rfl,
    ((CopyEntry.keeps r d).trans keep).trans (CopyReturn.keeps s d), copied⟩

end M0.Runtime.Allocation
