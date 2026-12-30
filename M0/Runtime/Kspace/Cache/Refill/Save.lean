import M0.Runtime.Kspace.Cache.Refill.Layout
import M0.Runtime.Kspace.Pool.Save.Proof

/-! The pool saves its own caller below the allocator frame. All
callee-saved registers above s6 remain untouched. -/
namespace M0.Runtime.Kspace.Cache.Refill
open MachCSL M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t u v : State} {d : Nat}

theorem save (r : Room d) (sp : s.regs.get 2 = allocatorSP d)
    (gp : s.regs.get 3 = KA.cpuLocal) (space : Walk.StackSpace s.mem) :
    ∃ t, Early.run Pool.Save.entry s Pool.Save.sites imageBank = some (Pool.Save.exitPC,t) ∧
      Saved s t d := by
  have slot := r.pool
  have shift := (congrArg (· + Pool.frameShift) sp).trans r.poolStep
  have cells := StackStores.ready (assignments (s.regs.set 2 (poolSP d)) Pool.Save.slots)
    space slot.ready
  refine ⟨_,Pool.Save.executeAt shift cells,rfl,gp,rfl,rfl,?_,?_,
    StackStores.spill _ _ _ space slot.ready slot.apart (by decide +kernel),
    StackStores.footprint _ _ _ _ slot.bounds⟩
  · change CpuLocal.address (s.regs.get 3) KA.cpuLocal KA.localPool = _
    rw [gp,CpuLocal.primary]
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem writes (h : Ready s d) (jump : Next.Request.Post s u) :
    Writes s.mem u.mem (Request.first d) 40 := by
  rw [jump.mem]
  exact h.room.footprint h.stack

theorem cacheReady (h : Ready s d) (jump : Next.Request.Post s u) : Enter.Ready u := by
  have stores := writes h jump
  refine ⟨?_,jump.size,stores.keep h.free (.inl (Nat.le_trans h.room.below (by decide +kernel))),
    stores.keep h.empty (.inl (Nat.le_trans h.room.below (by decide +kernel)))⟩
  rw [jump.address,Next.cache,h.gp,CpuLocal.primary]

theorem poolSpace (h : Ready s d) (jump : Next.Request.Post s u) (entered : Enter.Post u v) :
    Walk.StackSpace v.mem := fun hit => entered.writes.has ((writes h jump).has (h.space hit))

end M0.Runtime.Kspace.Cache.Refill
