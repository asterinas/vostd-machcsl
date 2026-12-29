import M0.Runtime.Allocation.LoopRegs

/-! Feed the physical allocation result to the linked memcpy via the
linear mapping. Keep the physical address live in s4 and the address of
the following pointer slot in s8. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def copying (b : BootConfig) (j : Nat) (d : PAddr) (r : RegMap) :=
  let u := ((r.set 10 1).set 20 d).set 24 (ptr b (j+1))
  let v := ((u.set 10 (direct d)).set 11 KA.cpuLocal).set 12 4096
  (v.set 1 (PcRel.upper (rv_pc% KA.copyBsp [70]) KA.memcpy)).set 1 copyLink

variable {b : BootConfig} {j : Nat} {r : RegMap} {d : PAddr}

theorem copyArguments (b : BootConfig) (j : Nat) (r : RegMap) (sp : r.get 2 = callerSP) :
    CopyArgs d (copying b j d r) := ⟨rfl,sp,rfl,rfl,rfl⟩

theorem prepareStore (h : LoopRegs b j r) : StoreArgs b j (copying b j d r) d :=
  ⟨⟨h.sp, h.count, h.tablePtr, h.size, h.source, h.todo, h.linear, h.slotPtr⟩,rfl,rfl⟩

private def ready (b : BootConfig) (j : Nat) (d : PAddr) (r : RegMap) :=
  ((((r.set 11 d).set 18 4096).set 19 KA.cpuLocal).set 22 offset).set 23 (ptr b j)

private theorem setup (b : BootConfig) (j : Nat) (d : PAddr) (r : RegMap) (m : Memory) :
    program.step b.ram (rv_pc% KA.copyBsp [65]) ⟨(ready b j d r).set 10 1,m⟩ =
      some (KA.memcpy, ⟨copying b j d (ready b j d r),m⟩) := by
  let val := applyWord (· + ·) 0#64 d
  let after := applyWord (· + ·) (ptr b j) 8
  let va := applyWord (· + ·) d offset
  have eq : program.step b.ram (rv_pc% KA.copyBsp [65]) ⟨(ready b j d r).set 10 1,m⟩ =
      some (KA.memcpy,
        ⟨((((((((ready b j d r).set 10 1).set 20 val).set 24 after).set 10 va).set 11
          KA.cpuLocal).set 12 4096).set 1 (PcRel.upper (rv_pc% KA.copyBsp [70]) KA.memcpy)).set 1 copyLink,m⟩) := by
    unfold val after va
    kernel_rfl
  have ev : val = d := by unfold val; rw [applyWord_eq, BitVec.zero_add]
  have ea : after = ptr b (j+1) := by unfold after; rw [applyWord_eq, ptr_succ]
  have el : va = direct d := by unfold va; rw [applyWord_eq, BitVec.add_comm]; rfl
  rw [ev,ea,el] at eq
  exact eq

theorem prepare (h : LoopRegs b j r) (ok : r.get 10 = 1) (pa : r.get 11 = d) (m : Memory) :
    program.run b.ram pageLink ⟨r,m⟩ 2 = some (KA.memcpy, ⟨copying b j d r,m⟩) := by
  have guard : program.step b.ram pageLink ⟨r.set 10 1,m⟩ =
      some ((rv_pc% KA.copyBsp [65]), ⟨(r.set 10 1).set 10 1,m⟩) := by kernel_rfl
  rw [set_known _ _ _ ok] at guard
  have setup := setup b j d r m
  unfold ready at setup
  rw [set_known _ _ _ pa, set_known _ _ _ h.size, set_known _ _ _ h.source,
    set_known _ _ _ h.linear, set_known _ _ _ h.slotPtr] at setup
  exact first guard (first setup rfl)

theorem copyAndReturn {m : Memory} {allowHigh : Bool} (p : Plan b allowHigh) (q : Page b d)
    (h : LoopRegs b j r) (ok : r.get 10 = 1) (pa : r.get 11 = d)
    (src : Readable m sourcePA) (dest : Readable m d) :
    ∃ t : State, program.run b.ram pageLink ⟨r,m⟩ 523 = some (copyLink,t) ∧
      StoreArgs b j t.regs d ∧ t.regs.get 3 = r.get 3 ∧ Copied m t.mem d 512 := by
  obtain ⟨t,run,sp,keep,w⟩ := copyPage p q (copyArguments (d := d) b j _ h.sp) src dest
  exact ⟨t, transfer (prepare h ok pa m) run, (prepareStore (d := d) h).keep sp keep,
    keep 3 (by decide), w⟩

end M0.Runtime.Allocation
