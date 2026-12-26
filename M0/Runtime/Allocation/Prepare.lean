import M0.Runtime.Allocation.LoopRegs

/-! Feed the physical allocation result to the linked memcpy via the
linear mapping. Keep the physical address live in s4 and the address of
the following pointer slot in s8. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def copying (b : BootConfig) (j : Nat) (r : RegMap) :=
  let u := ((r.set 10 1).set 20 (dst b j)).set 24 (ptr b (j+1))
  let v := ((u.set 10 (direct (dst b j))).set 11 KA.cpuLocal).set 12 4096
  (v.set 1 (KA.copyBsp + 0xc6 + 0xe000)).set 1 copyLink

variable {b : BootConfig} {j : Nat} {r : RegMap}

theorem copyArguments (b : BootConfig) (j : Nat) (r : RegMap) (sp : r.get 2 = callerSP) :
    CopyArgs (dst b j) (copying b j r) := ⟨rfl,sp,rfl,rfl,rfl⟩

theorem prepareStore (h : LoopRegs b j r) : StoreArgs b j (copying b j r) :=
  ⟨⟨h.sp, h.count, h.tablePtr, h.size, h.source, h.todo, h.linear, h.slotPtr⟩,rfl,rfl⟩

private def ready (b : BootConfig) (j : Nat) (r : RegMap) :=
  ((((r.set 11 (dst b j)).set 18 4096).set 19 KA.cpuLocal).set 22 offset).set 23 (ptr b j)

private theorem setup (b : BootConfig) (j : Nat) (r : RegMap) (m : Memory) :
    program.step b.ram (KA.copyBsp + 0xb8) ⟨(ready b j r).set 10 1,m⟩ =
      some (KA.memcpy, ⟨copying b j (ready b j r),m⟩) := by
  let val := applyWord (· + ·) 0#64 (dst b j)
  let after := applyWord (· + ·) (ptr b j) 8
  let va := applyWord (· + ·) (dst b j) offset
  have eq : program.step b.ram (KA.copyBsp + 0xb8) ⟨(ready b j r).set 10 1,m⟩ =
      some (KA.memcpy,
        ⟨((((((((ready b j r).set 10 1).set 20 val).set 24 after).set 10 va).set 11
          KA.cpuLocal).set 12 4096).set 1 (KA.copyBsp + 0xc6 + 0xe000)).set 1 copyLink,m⟩) := by
    unfold val after va
    kernel_rfl
  have ev : val = dst b j := by unfold val; rw [applyWord_eq, BitVec.zero_add]
  have ea : after = ptr b (j+1) := by unfold after; rw [applyWord_eq, ptr_succ]
  have el : va = direct (dst b j) := by unfold va; rw [applyWord_eq, BitVec.add_comm]; rfl
  rw [ev,ea,el] at eq
  exact eq

theorem prepare (h : LoopRegs b j r) (ok : r.get 10 = 1) (pa : r.get 11 = dst b j) (m : Memory) :
    program.run b.ram pageLink ⟨r,m⟩ 2 = some (KA.memcpy, ⟨copying b j r,m⟩) := by
  have guard : program.step b.ram pageLink ⟨r.set 10 1,m⟩ =
      some (KA.copyBsp + 0xb8, ⟨(r.set 10 1).set 10 1,m⟩) := by kernel_rfl
  rw [set_known _ _ _ ok] at guard
  have setup := setup b j r m
  unfold ready at setup
  rw [set_known _ _ _ pa, set_known _ _ _ h.size, set_known _ _ _ h.source,
    set_known _ _ _ h.linear, set_known _ _ _ h.slotPtr] at setup
  exact first guard (first setup rfl)

theorem copyAndReturn {m : Memory} (p : Plan b) (q : Page b (dst b j))
    (h : LoopRegs b j r) (ok : r.get 10 = 1) (pa : r.get 11 = dst b j)
    (src : Readable m sourcePA) (dest : Readable m (dst b j)) :
    ∃ t : State, program.run b.ram pageLink ⟨r,m⟩ 523 = some (copyLink,t) ∧
      StoreArgs b j t.regs ∧ t.regs.get 3 = r.get 3 ∧ Copied m t.mem (dst b j) 512 := by
  obtain ⟨t,run,sp,keep,w⟩ := copyPage p q (copyArguments _ _ _ h.sp) src dest
  exact ⟨t, transfer (prepare h ok pa m) run, (prepareStore h).keep sp keep,
    keep 3 (by decide), w⟩

end M0.Runtime.Allocation
