import M0.Runtime.Allocation.Spill.Geometry

/-! The actual early_alloc call for one AP. Both return paths preserve
all table slots and prior copies. A change to either bump pointer is
permitted in the source page observed by the following memcpy. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable {b : BootConfig} {l : Layout b} {m t : Memory} {j stop : Nat} {r : RegMap}

theorem Backed.keep (h : Backed l m stop) (w : Shape m t) : Backed l t stop :=
  ⟨w.readable h.src,fun _ hi => w.has (h.table _ hi),fun _ hi => w.readable (h.dest _ hi),
    fun _ hi => w.whole (h.whole _ hi)⟩

theorem widen (h : Changes m t) : Changes m t 16 := by
  refine ⟨h.toShape,fun word hi stack lk cur => h.keep word hi stack lk ?_⟩
  unfold apart at cur ⊢
  omega

theorem preserveTemplate (h : Template m) (w : Changes m t 16) : Template t := by
  obtain ⟨v,hv,hz⟩ := h.id
  refine ⟨w.keep h.relocated ?_ ?_ ?_ ?_,w.keep h.mode ?_ ?_ ?_ ?_,v,w.keep hv ?_ ?_ ?_ ?_,hz⟩
  all_goals decide +kernel

/-- The write footprint of this call, including the live source.
Unlike Changes, this also states preservation above the kernel. -/
structure Issued (l : Layout b) (j : Nat) (m t : Memory) : Prop extends Changes m t 16 where
  fields : Fields l.arena t (l.lo (j+1)) 0 (l.hi (j+1))
  above : ∀ {a n v}, (table b).toNat ≤ a.toNat → Word m a n v → Word t a n v

private theorem wrote (v : l.Valid stop)
    (writes : WritesFor m t pageLink (l.lo j) (l.hi j) 4096 (some (l.target j)))
    (f : Fields l.arena t (l.lo (j+1)) 0 (l.hi (j+1))) : Issued l j m t := by
  rcases writes with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · refine ⟨widen (.returned _ _ _),f,?_⟩
    intro a n val low word
    rw [v.plan.table_eq] at low
    refine other (other (other (other word ?_ _) ?_ _) ?_ _) ?_ _
    all_goals exact Or.inl (Nat.le_trans (by decide +kernel) low)
  have shape : Shape m (Fallback.highMem apFrame m pageLink (l.hi j + 4096)) :=
    (((Shape.put _ _ _ _).trans (.put _ _ _ _)).trans (.put _ _ _ _)).trans (.put _ _ _ _)
  refine ⟨⟨shape,?_⟩,f,?_⟩
  · intro a n val word _ stack lock cur
    have loc : (alloc+0x38).toNat = bump.toNat + 8 := by decide +kernel
    refine other (other (other (other word stack _) lock _) ?_ _) ?_ _
    all_goals unfold apart at lock cur ⊢; omega
  intro a n val low word
  rw [v.plan.table_eq] at low
  refine other (other (other (other word ?_ _) ?_ _) ?_ _) ?_ _
  all_goals exact Or.inl (Nat.le_trans (by decide +kernel) low)

theorem Layout.Valid.pageArgs (v : l.Valid stop) (j : Nat) :
    4096 ≤ (l.lo j).toNat ∧ PageArgs (l.lo j) 4096 := by
  have low : 4096 ≤ (l.lo j).toNat := by
    have start := v.tableRequest.low
    rw [v.low_eq,← v.plan.tableEnd]
    omega
  have req : PageArgs (l.lo j) 4096 := by
    refine ⟨?_,by decide,by decide,?_⟩
    · have cut := v.cut_lt
      rw [Layout.lo,v.plan.dst_eq (by omega),v.plan.dst_aligned]
    have cap := Nat.le_trans (v.low_fit j) l.arena.below
    change (l.lo j).toNat + 4096 < 2^64
    omega
  exact ⟨low,req⟩

theorem issue (v : l.Valid stop) (more : j < stop) (h : LoopRegs b j r)
    (f : Fields l.arena m (l.lo j) 0 (l.hi j)) :
    ∃ (k : Nat) (t : State), 14 ≤ k ∧ k ≤ 17 ∧
      program.run b.ram loopPC ⟨r,m⟩ k = some (pageLink,t) ∧
      LoopRegs b j t.regs ∧ t.regs.get 3 = r.get 3 ∧ t.regs.get 10 = 1 ∧
      t.regs.get 11 = l.target j ∧ Issued l j m t.mem := by
  have bank : imageBank.Within l.arena.ram := v.bank.symm ▸ v.plan.image
  obtain ⟨low,req⟩ := v.pageArgs j
  have call := allocatePages (r := issued r) bank low req
    (v.high_aligned (Nat.le_of_lt more)) f h.sp rfl rfl
  change Call l.arena (issued r) m _ _ _
    ((Pools.Cursors.ofTails l.arena (l.lo j) (l.hi j)).step 4096) at call
  rw [v.step more] at call
  obtain ⟨k,t,small,large,run,reply,writes,fields⟩ := call
  have pc : jumpPc ((issued r).get 1) = pageLink := by
    change jumpPc pageLink = pageLink
    decide +kernel
  rw [v.bank,pc] at run
  change Returns (issued r) t.regs (l.target j) at reply
  exact ⟨k+1,t,by omega,by omega,first (Allocation.issue h m) run,
    h.keep (reply.stack.trans h.sp) ((issueKeeps r).trans reply.keeps),reply.gp,reply.some,
    reply.data,wrote v writes fields⟩

end M0.Runtime.Allocation.Spill
