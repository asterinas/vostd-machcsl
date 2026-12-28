import M0.Runtime.Allocation.Commit

/-! Execution of early_alloc from its entry to the caller, for any
page-aligned fitting request. In particular neither the program result
nor a branch sequence is required as a hypothesis. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : Pools.Arena} {m : Memory} {r : RegMap} {tail size upper : PAddr} {f : CallFrame}

/-- Only the ordinary caller-saved registers can change. -/
structure Returns (r t : RegMap) (a : PAddr) : Prop where
  link : t.get 1 = r.get 1
  stack : t.get 2 = r.get 2
  gp : t.get 3 = r.get 3
  saved : ∀ i : Reg, i.toNat = 8 ∨ i.toNat = 9 ∨ 18 ≤ i.toNat → t.get i = r.get i
  some : t.get 10 = 1
  data : t.get 11 = a

theorem preserved (r : RegMap) (size tail : PAddr) (b : Pools.Arena) :
    Returns r (resultRegs r size tail b) tail := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro i hi
  have diff (k : Reg) (hk : k.toNat < 8 ∨ (10 ≤ k.toNat ∧ k.toNat < 18)) : i ≠ k := by
    intro eq
    rw [eq] at hi
    omega
  simp only [resultRegs, successRegs, updateRegs, limitRegs, sumRegs, plusRegs, tailRegs,
    maskRegs, alignRegs, sizeRegs, activeRegs, entered, args, RegMap.get, RegMap.set]
  repeat' rw [ite_eq_right (diff _ (by decide +kernel))]

private theorem runArgs (p : imageBank.Within b.ram) (req : Request b tail size)
    (h : Fields b m tail 0 upper f) (sp : r.get 2 = f.sp) :
    program.run b.ram KA.earlyAlloc ⟨args r size,m⟩ 13 =
      some (jumpPc (r.get 1), ⟨resultRegs r size tail b,
        returned m (r.get 1) (tail + size) f⟩) := by
  have hs : (args r size).get 2 = f.sp := sp
  have acq := (h.save (r.get 1)).acquire
  refine first (prologue p hs h.stack) ?_
  refine first (acquire (r := args r size) (h.save (r.get 1))) ?_
  refine first (acquired _ _ _) ?_
  refine first (proceed _ _) ?_
  refine first (active p acq) ?_
  refine first (sizeCheck (r := r) req.args) ?_
  refine first (alignment _ _ _ _) ?_
  refine first (maskCheck _ _ _ _) ?_
  refine first (tailCheck p req.args acq) ?_
  refine first (sumCheck p req.args acq) ?_
  have step := limitCheck (r := r) (size := size) p acq
  rw [req.branches.2] at step
  refine first step ?_
  refine first (choose _ _ _ _ _ _) ?_
  refine first (commit p sp h) ?_
  rfl

theorem allocateLow (p : imageBank.Within b.ram) (req : Request b tail size) (h : Fields b m tail 0 upper f)
    (sp : r.get 2 = f.sp) (alignment : r.get 10 = 4096) (amount : r.get 11 = size) :
    let t := resultRegs r size tail b
    let out := returned m (r.get 1) (tail + size) f
    program.run b.ram KA.earlyAlloc ⟨r,m⟩ 13 = some (jumpPc (r.get 1), ⟨t,out⟩) ∧
      Returns r t tail ∧ Fields b out (tail + size) 0 upper f := by
  have run := runArgs p req h sp
  unfold args at run
  rw [set_known r _ _ alignment, set_known r _ _ amount] at run
  exact ⟨run, preserved _ _ _ _, h.returned _ _⟩

/-- The AP path uses the low pool with a fresh high cursor. -/
theorem allocate {b : BootConfig} {allowHigh : Bool} (p : Plan b allowHigh) (req : Request b tail size) (h : Fields b m tail)
    (sp : r.get 2 = callerSP) (alignment : r.get 10 = 4096) (amount : r.get 11 = size) :
    let t := resultRegs r size tail b
    let out := returned m (r.get 1) (tail + size)
    program.run b.ram KA.earlyAlloc ⟨r,m⟩ 13 = some (jumpPc (r.get 1), ⟨t,out⟩) ∧
      Returns r t tail ∧ Fields b out (tail + size) :=
  allocateLow p.image req h sp alignment amount

end M0.Runtime.Allocation
