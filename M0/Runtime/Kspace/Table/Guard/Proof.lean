import M0.Runtime.Kspace.Table.Guard.Spec
import M0.Runtime.Kspace.Pool.Remove.Count
import M0.Runtime.Metadata.Borrow.Guard.Proof

/-! The lock receives the canonical pointer to the same descriptor.
Masking off the low six bits has no effect because the page address
was aligned. The counter update comes from the shared guard proof. -/
namespace M0.Runtime.Kspace.Table.Guard
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (core literal move)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t : State} {a : PAddr} {x : BitVec 32}

def called (s : State) :=
  (s.set 1 (PcRel.upper entry KA.incGuard)).set 1 resumePC

theorem enterRun (s : State) :
    Early.run entry s enter imageBank = some (KA.incGuard,called s) := by
  apply Instruction.link (ops := rv_ops% enter) (by kernel_rfl)
  erw [core 1 (PcRel.upper entry KA.incGuard)]
  kernel_rfl

def lockArgs (s : State) (a : PAddr) :=
  let u := ((s.set 19 1).set 10 ((1 : PAddr) <<< 45)).set 11 (-4096)
  let u := ((u.set 10 (a >>> 6)).set 11 ((-4096 : PAddr) >>> 6)).set 12 (-1)
  let u := ((u.set 10 (a >>> 6)).set 12 Setup.metaBase).set 10 (Unused.cursor a)
  let u := (u.set 9 (PcRel.upper literalPC location)).set 9 location
  let u := (u.set 11 (s.regs.get 2 + 39)).set 12 location
  (u.set 1 (PcRel.upper callPC exitPC)).set 1 returnPC

theorem setupRun (descriptor : t.regs.get 8 = Slot.va a 0) (aligned : a.toNat % 4096 = 0) :
    Early.run resumePC t setup imageBank = some (exitPC,lockArgs t a) := by
  have slot : Slot.va a 0 = Unused.cursor a := BitVec.add_zero _
  have unbias : ((1 : PAddr) <<< 45) + t.regs.get 8 = a >>> 6 := by
    rw [descriptor,slot,BitVec.add_comm,Pool.Remove.unbias]
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [literal 1,Segment.shl ((1 : PAddr) <<< 45),core 11 (-4096),
    Segment.add (a >>> 6) (by exact unbias),Segment.shr ((-4096 : PAddr) >>> 6),
    core 12 (-1),Segment.mask (a >>> 6) (by exact Pool.Remove.masked aligned),
    Segment.shl Setup.metaBase (by exact (by decide +kernel : (-1 : PAddr) <<< 45 = Setup.metaBase)),
    Segment.add (Unused.cursor a),core 9 (PcRel.upper literalPC location),
    core 9 location,Steps.addi (t.regs.get 2 + 39),move location,
    core 1 (PcRel.upper callPC exitPC)]
  kernel_rfl

theorem held (out : Borrow.Guard.Post x (called s) t) :
    ∀ k : BitVec 5, k ∉ [1,10,11,12] → t.regs.get k = s.regs.get k := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d⟩ := hk
  simp only [out.regs,Borrow.Guard.resultAt,Borrow.Guard.addressRegsAt,
    called,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right d]

theorem post (h : Ready s a x) (out : Borrow.Guard.Post x (called s) t) :
    Post s (lockArgs t a) a x := by
  refine ⟨rfl,held out 2 (by decide),(held out 8 (by decide)).trans h.descriptor,rfl,
    (BitVec.add_zero _).symm,congrArg (· + 39) (held out 2 (by decide)),rfl,rfl,?_,
    out.updated,out.writes⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,f⟩ := hk
  have eq := held out k (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨a,c,d,e⟩)
  rw [← eq]
  simp only [lockArgs,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right d,ite_eq_right e,ite_eq_right f]

end M0.Runtime.Kspace.Table.Guard
