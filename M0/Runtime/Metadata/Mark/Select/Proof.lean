import M0.Runtime.Metadata.Mark.Select.Read

/-! Select a jump-table target using the actual byte read from the
published record. The stop branch never touches the jump table. -/
namespace M0.Runtime.Metadata.Mark.Select
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare M0.Regions.Normalize Allocation Borrow
open PadIntegral (branch move)

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

private def jumpOps := rv_ops% dispatch
private def moreOps := rv_ops% more

variable {s : State} {first : Bool} {x : Region} {j : Nat} {a : PAddr}

theorem inspect (h : Ready j a x first s) :
    Route header Start.loopPC s (if a < stop x then dispatchPC else Start.exitPC)
      ⟨values s.regs j a x first,s.mem⟩ := by
  have begin := beginRow h
  cases first
  · exact (Route.exactRun begin).append ((Route.exactRun (regular h)).left _)
  rw [ite_eq_left (h.firstRow rfl).2]
  exact (Route.exactRun begin).append
    (((Route.exactRun (peek h)).append (Route.exactRun (initialFields h))).right _)

def dispatched (r : RegMap) (j : Nat) (x : Region) :=
  let v := (r.set 21 (cursor j)).set 10 (x.tag.zeroExtend 64)
  let w := (v.set 10 (x.tag.zeroExtend 64 <<< 3)).set 10 (jumpAt x.tag)
  w.set 10 (target x.tag)

theorem lookup (h : Ready j a x first s) :
    let r := values s.regs j a x first
    Early.run dispatchPC ⟨r,s.mem⟩ dispatch imageBank =
      some (target x.tag,⟨dispatched r j x,s.mem⟩) := by
  have even : jumpPc (target x.tag) = target x.tag := by
    have known := h.known
    simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with e|e|e|e <;> rw [e] <;> decide +kernel
  have base : (values s.regs j a x first).get 18 = jumpBase := by
    cases first <;> exact h.jumps
  dsimp only
  apply Instruction.link (ops := jumpOps) (by kernel_rfl)
  unfold jumpOps
  erw [move (cursor j) (by cases first <;> rfl),
    PadIntegral.load (op := .lbu) (x := x.tag) h.record.tag (by cases first <;> exact last j),
    Segment.shl (x.tag.zeroExtend 64 <<< 3),
    Segment.add (jumpAt x.tag) (by
      change (x.tag.zeroExtend 64 <<< 3) + (values s.regs j a x first).get 18 = _
      rw [base,BitVec.add_comm]; rfl),
    PadIntegral.load (op := .ld) (x := target x.tag) (h.jump _ h.known) (by
      change jumpAt x.tag + 0 = _; exact BitVec.add_zero _)]
  exact PadIntegral.jump (by exact even)

theorem run (h : Ready j a x first s) :
    ∃ t, Route sites Start.loopPC s (dest a x) t ∧ Post j a x s t := by
  have route := inspect h
  unfold dest
  by_cases hit : a < stop x
  · rw [ite_eq_left hit] at route ⊢
    refine ⟨_,route.append (Route.exactRun (lookup h)),?_⟩
    cases first <;> exact ⟨rfl,rfl,h.info,rfl,fun _ =>
      ⟨⟨h.base,h.jumps,h.limit,h.mask,rfl⟩,rfl,rfl,rfl⟩⟩
  rw [ite_eq_right hit] at route ⊢
  refine ⟨_,route.left _,?_⟩
  cases first <;> exact ⟨rfl,rfl,h.info,rfl,fun h => (hit h).elim⟩

def resume (j : Nat) := if j = 0 then Start.exitPC else Start.loopPC

private theorem ended {r : RegMap} (regs : Registers r j) (bound : j ≤ capacity) :
    bcond .BEQ (r.get 21) (r.get 8) = decide (j = 0) := by
  rw [regs.endp,regs.base,bcond]
  by_cases eq : j = 0
  · subst j; rfl
  rw [decide_eq_false eq,beq_eq_false_iff_ne]
  intro hit
  change j ≤ 512 at bound
  have small : 24*j < 2^64 := by omega
  have zero := congrArg BitVec.toNat (show BitVec.ofNat 64 (24*j) = 0 from by
    apply (BitVec.add_right_inj (KA.earlyInfo+0x38)).mp
    erw [BitVec.add_zero]
    exact hit)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at zero
  change 24*j = 0 at zero
  omega

theorem again (regs : Registers s.regs j) (bound : j ≤ capacity) :
    Early.run nextPC s more imageBank = some (resume j,⟨s.regs.set 10 1,s.mem⟩) := by
  apply Instruction.link (ops := moreOps) (by kernel_rfl)
  unfold moreOps
  erw [PadIntegral.literal 1,
    branch (dest := Start.exitPC) (decide (j = 0)) (by decide +kernel)
      (by exact ended (r := s.regs) regs bound) (by kernel_rfl)]
  unfold resume
  by_cases h : j = 0
  · rw [ite_eq_left h,decide_eq_true h]; rfl
  rw [ite_eq_right h,decide_eq_false h]; rfl

end M0.Runtime.Metadata.Mark.Select
