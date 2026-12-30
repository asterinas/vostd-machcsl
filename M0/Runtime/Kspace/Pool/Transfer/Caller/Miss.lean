import M0.Runtime.Kspace.Pool.Transfer.Caller.Select

/-! The first miss compares the order against two. A later miss
decrements s5, then uses a signed comparison. For orders below 32
these tests have identical control flow. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {α : Type} {w : Model α} {x : α} {r : RegMap} {s : State} {d k : Nat}
    {again : Bool}

def failedPC (k : Nat) := if 2 ≤ k then predPC else popPC

structure Missed (w : Model α) (x : α) (d k : Nat) (r : RegMap) (s : State) : Prop
    extends Live w x r d s where
  src : s.regs.get 19 = w.src
  dst : s.regs.get 8 = w.dst
  limit : s.regs.get 20 = 2
  count : 2 ≤ k → s.regs.get 21 = ord (k+1)

theorem shortRun (order : s.regs.get 9 = ord k) (lo : k < 2) :
    Early.run missPC s miss imageBank = some (popPC,s.set 20 2) := by
  have cmp : bcond .BLTU (s.regs.get 9) 2 = true := by
    rw [order,bcond,BitVec.ult_eq_decide,decide_eq_true_eq,ord_nat (by omega)]
    exact lo
  apply Instruction.link (ops := rv_ops% miss) (by kernel_rfl)
  erw [PadIntegral.literal 2,PadIntegral.branch (dest := popPC) true (by decide +kernel)
    (by exact cmp) (by kernel_rfl)]
  rfl

theorem retryRun (tag : s.regs.get 10 = 0) :
    Early.run retryPC s retry imageBank = some (advancePC,s) := by
  have set : s.set 10 0 = s := by unfold State.set; rw [set_known _ _ _ tag]
  suffices Early.run retryPC (s.set 10 0) retry imageBank =
      some (advancePC,(s.set 10 0).set 10 0) by rwa [set,set] at this
  kernel_rfl

theorem advanceRun (h : Reply w x d k r s true none) (small : k < 32) :
    Early.run advancePC s advance imageBank =
      some (failedPC k,s.set 21 (ord (k+1))) := by
  obtain ⟨limit,count⟩ := h.count rfl
  have dec : s.regs.get 21 + (-1) = ord (k+1) := by
    rw [count]
    change BitVec.ofNat 64 ((k+1)+1) + (-1) = _
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have cmp : bcond .BLT (s.regs.get 20) (ord (k+1)) = decide (2 ≤ k) := by
    rw [limit]
    exact (by decide +kernel : ∀ i : Fin 32,
      bcond .BLT 2 (ord (i.val+1)) = decide (2 ≤ i.val)) ⟨k,small⟩
  apply Instruction.link (ops := rv_ops% advance) (by kernel_rfl)
  erw [Steps.addi (ord (k+1)) (by exact dec),PadIntegral.branch (dest := predPC) _
    (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF} (m : Machine p w)
include m

theorem missPath (h : Reply w x d k r s again none) (small : k < 32) :
    ∃ t, Exec p (returnPC again) s (failedPC k) t ∧ Missed w x d k r t ∧ t.mem = s.mem := by
  cases again with
  | false =>
    have start := failed h.tag
    by_cases lo : 2 ≤ k
    · rw [failedPC,ite_eq_left lo]
      have run := run_chain start (more h.order lo (by omega))
      refine ⟨_,m.linear run ?_,⟨h.toActive.toLive.change (t := below s k) rfl rfl ?_,
        h.src,h.dst,rfl,fun _ => rfl⟩,rfl⟩
      · intro i hi
        simp only [Transfer.rows,code,List.map_append,List.mem_append] at hi ⊢
        grind only
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [failedPC,ite_eq_right lo]
    have run := run_chain start (shortRun h.order (by omega))
    refine ⟨_,m.linear run ?_,⟨h.toActive.toLive.change (t := s.set 20 2) rfl rfl ?_,
      h.src,h.dst,rfl,fun bad => False.elim (lo bad)⟩,rfl⟩
    · intro i hi
      simp only [Transfer.rows,code,List.map_append,List.mem_append] at hi ⊢
      grind only
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  | true =>
    have run := run_chain (retryRun h.tag) (advanceRun h small)
    refine ⟨_,m.linear run ?_,⟨h.toActive.toLive.change (t := s.set 21 (ord (k+1))) rfl rfl ?_,
      h.src,h.dst,(h.count rfl).1,fun _ => rfl⟩,rfl⟩
    · intro i hi
      simp only [Transfer.rows,code,List.map_append,List.mem_append] at hi ⊢
      grind only
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem emptyPath (h : Reply w x d k r s again none) (lo : k < 2) :
    ∃ t, Exec p (returnPC again) s (jumpPc (r.get 1)) t ∧ Result w x d r s.mem t := by
  obtain ⟨u,first,done,mem⟩ := missPath m h (by omega)
  rw [failedPC,ite_eq_right (Nat.not_le.mpr lo)] at first
  obtain ⟨t,last,result⟩ := stop m done.toLive
  exact ⟨t,first.trans last,mem ▸ result⟩

end M0.Runtime.Kspace.Pool.Transfer.Caller
