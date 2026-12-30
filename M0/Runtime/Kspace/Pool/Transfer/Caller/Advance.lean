import M0.Runtime.Kspace.Pool.Transfer.Caller.Insert

/-! The right shift tests the number of completed calls before
incrementing the cursor. It yields zero exactly until the last
order-17 chunk has been inserted. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {α : Type} {w : Model α} {x : α} {r : RegMap} {s : State} {d k i : Nat}
    {a : PAddr}

def count := rv_sites% KA.poolTransferSnapshot [countPC,addPC]
def quotient (k i : Nat) := ord i >>> Sail.BitVec.extractLsb (ord (k-17)) 5 0
def stepPC (k i : Nat) := if i < 2^(k-17) then loopPC else lastPC
def advanced (s : State) (a : PAddr) (k i : Nat) :=
  ((s.set 10 (quotient k i)).set 18 (a + Buddy.size 17)).set 19 (ord (i+1))

theorem quotient_zero (small : k < 32) (bound : i ≤ 2^(k-17)) :
    bcond .BEQ (quotient k i) 0 = decide (i < 2^(k-17)) := by
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) (show k-17 ≤ 14 by omega)
  have mask : (Sail.BitVec.extractLsb (ord (k-17)) 5 0).toNat = k-17 :=
    (by decide +kernel : ∀ j : Fin 32,
      (Sail.BitVec.extractLsb (ord (j.val-17)) 5 0).toNat = j.val-17) ⟨_,small⟩
  have zero : quotient k i = 0 ↔ i < 2^(k-17) := by
    rw [BitVec.toNat_eq]
    change (ord i >>> (Sail.BitVec.extractLsb (ord (k-17)) 5 0).toNat).toNat = 0 ↔ _
    rw [mask,BitVec.toNat_ushiftRight,ord_nat (by omega),Nat.shiftRight_eq_div_pow,
      Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))]
  rw [Bool.eq_iff_iff,bcond]
  simp only [beq_iff_eq,decide_eq_true_eq,zero]

theorem advanceRunLoop (h : Iteration w x d k r s a i) (small : k < 32)
    (bound : i ≤ 2^(k-17)) :
    Early.run countPC s (count ++ add) imageBank = some (stepPC k i,advanced s a k i) ∧
      Iteration w x d k r (advanced s a k i) (a + Buddy.size 17) (i+1) := by
  have value : (IntegerOp.srl 19 9).value s.regs = quotient k i := by
    rw [IntegerOp.value,h.index,h.shift]; rfl
  have stride : s.regs.get 18 + s.regs.get 20 = a + Buddy.size 17 := by
    rw [h.address,h.stride]
  have inc : s.regs.get 19 + 1 = ord (i+1) := by rw [h.index,ord,ord,BitVec.ofNat_add]; rfl
  refine ⟨?_,⟨h.toLive.change (t := advanced s a k i) rfl rfl ?_,h.dest,h.shift,rfl,rfl,h.stride⟩⟩
  · apply Instruction.link (ops := rv_ops% (count ++ add)) (by kernel_rfl)
    erw [Steps.alu (quotient k i) (by exact value),Segment.add (a + Buddy.size 17)
      (by exact stride),Steps.addi (ord (i+1)) (by exact inc),
      PadIntegral.branch (dest := loopPC) _ (by decide +kernel)
        (by exact quotient_zero small bound) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem countCode : code count = [(countPC,countRow)] := by kernel_rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF} (m : Machine p w)
include m

theorem advancePath (h : Iteration w x d k r s a i) (small : k < 32)
    (bound : i ≤ 2^(k-17)) :
    ∃ t, Exec p countPC s (stepPC k i) t ∧
      Iteration w x d k r t (a + Buddy.size 17) (i+1) ∧ t.mem = s.mem := by
  obtain ⟨run,ok⟩ := advanceRunLoop h small bound
  refine ⟨_,m.linear run ?_,ok,rfl⟩
  intro j hj
  rw [Transfer.rows,← countCode]
  simp only [code,List.map_append,List.mem_append] at hj ⊢
  grind only

theorem lastPath (h : Live w x r d s) :
    ∃ t, Exec p lastPC s (jumpPc (r.get 1)) t ∧ Result w x d r s.mem t := by
  have jump : Early.run lastPC s last imageBank = some (popPC,s) := by kernel_rfl
  have first := m.linear jump (by
    intro j hj
    simp only [Transfer.rows,code,List.map_append,List.mem_append] at hj ⊢
    grind only)
  obtain ⟨t,endPath,done⟩ := stop m h
  exact ⟨t,first.trans endPath,done⟩

end M0.Runtime.Kspace.Pool.Transfer.Caller
