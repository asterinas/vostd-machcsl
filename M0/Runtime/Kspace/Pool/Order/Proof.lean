import M0.Runtime.Kspace.Pool.Order.Spec

/-! Execute the shift, mask and multiply sequence used to compute the
order. Project only the live registers and the entire memory so all
other incoming register values and bytes remain arbitrary. -/
namespace M0.Runtime.Kspace.Pool.Order
open MachCSL LeanRV64D M0.Early Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private def seed (s : State) : State :=
  ⟨(((s.regs.set 10 4096).set 11 64).set 13 7).set 21 KA.localPool,s.mem⟩

private def live (out : PAddr × State) :=
  let (pc,t) := out
  (pc,t.regs.get 10,t.regs.get 11,t.regs.get 9,t.regs.get 18,t.regs.get 22,
    t.regs.get 1,t.regs.get 3,t.regs.get 2,t.regs.get 8,t.regs.get 21,t.mem,
    t.regs.get 23,t.regs.get 24,t.regs.get 25,t.regs.get 26,t.regs.get 27)

private theorem computed (bank : RamBank) (s : State) :
    (Early.run entry (seed s) sites bank).map live =
      some (exitPC,KA.localPool + 8,3,3,KA.localPool + 8,KA.globalPoolSize,
        returnPC,s.regs.get 3,s.regs.get 2,s.regs.get 8,KA.localPool,s.mem,
        s.regs.get 23,s.regs.get 24,s.regs.get 25,s.regs.get 26,s.regs.get 27) := by
  kernel_rfl

variable {s : State}

/-- This path only updates registers, so its execution is independent
of the memory bank used to validate loads and stores. -/
theorem runKeeping (bank : RamBank) (h : Ready s) :
    ∃ t, Early.run entry s sites bank = some (exitPC,t) ∧ Post s t ∧
      ∀ k ∈ [23,24,25,26,27], t.regs.get k = s.regs.get k := by
  have eq := computed bank s
  unfold seed at eq
  rw [set_known _ _ _ h.alignment,set_known _ _ _ h.width,
    set_known _ _ _ h.pages,set_known _ _ _ h.localPool] at eq
  obtain ⟨⟨pc,t⟩,steps,done⟩ := Option.map_eq_some_iff.mp eq
  simp only [live,Prod.mk.injEq] at done
  obtain ⟨rfl,pool,order,savedOrder,savedPool,global,ra,gp,sp,s0,s5,mem,h23,h24,h25,h26,h27⟩ := done
  refine ⟨t,steps,⟨pool,order,savedOrder,savedPool,global,ra,gp,sp,s0,
    s5.trans h.localPool.symm,mem⟩,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem runIn (bank : RamBank) (h : Ready s) :
    ∃ t, Early.run entry s sites bank = some (exitPC,t) ∧ Post s t := by
  obtain ⟨t,path,out,_⟩ := runKeeping bank h
  exact ⟨t,path,out⟩

theorem run (h : Ready s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t :=
  runIn imageBank h

end M0.Runtime.Kspace.Pool.Order
