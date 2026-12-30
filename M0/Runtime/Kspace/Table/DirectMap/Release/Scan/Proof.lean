import M0.Runtime.Kspace.Table.DirectMap.Release.Scan.Spec
import M0.Runtime.Kspace.Table.Enter.Lookup
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Steps

/-! One checked iteration reads slot j, tests V and RWX, then decrements
both the slot index and the pointer before testing the lower bound. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Scan
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (branch)
open Pool.Transfer.Caller (andi)
open Table.Enter (ord selected)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s : State} {bank : RamBank} {a : PAddr} {f : Bytes} {j lo : Nat}

def decrement := rv_sites% snapshot [stepPC,startPC]

def lowerCursor (s : State) (a : PAddr) (j : Nat) : State :=
  let t := (s.set 21 (ord j)).set 19 (s.regs.get 19 - s.regs.get 20)
  let t := t.set 26 (s.regs.get 26 - s.regs.get 20)
  t.set 24 (wordAt (direct a) j + (-8))

def tested (s : State) (pte : PAddr) := ((s.set 10 pte).set 11 1).set 11 (pte &&& 14)

def advance (s : State) (a pte : PAddr) (j : Nat) : State :=
  lowerCursor (tested s pte) a j

private theorem done (pos : lo ≤ j) (hi : j < 512) :
    bcond .BGEU (ord lo) (ord j) = decide (lo = j) := by
  by_cases eq : lo = j
  · rw [eq,decide_eq_true (rfl : j = j),bcond,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      BitVec.ult_iff_toNat_lt]
    exact Nat.lt_irrefl _
  rw [decide_eq_false eq,bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt]
  simp only [ord,BitVec.toNat_ofNat]
  omega

/-- Both a leaf test and a recursive return resume at this decrement. -/
theorem resume (bank : RamBank) (args : Args s a (j+1) lo) (pos : lo ≤ j) (hi : j < 512) :
    Early.run stepPC s decrement bank =
      some ((if lo = j then finishPC else startPC),lowerCursor s a j) := by
  have dec : s.regs.get 21 + (-1) = ord j := by
    rw [args.count,ord,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have test : bcond .BGEU (s.regs.get 22) (ord j) = decide (lo = j) := by
    rw [args.lower,done pos hi]
  apply Instruction.link (ops := rv_ops% decrement) (by kernel_rfl)
  erw [Steps.addi (ord j) (by exact dec),
    Steps.sub (s.regs.get 19 - s.regs.get 20),
    Steps.sub (s.regs.get 26 - s.regs.get 20),
    Steps.addi (wordAt (direct a) j + (-8))
      (by exact congrArg (fun x : PAddr => x + (-8)) args.cursor),
    branch (dest := finishPC) (decide (lo = j)) (by decide +kernel) (by exact test)
      (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem step (region : Memset.Region bank a 4096) (args : Args s a (j+1) lo)
    (pos : lo ≤ j) (hi : j < 512) (leaf : Leaf (selected f j)) :
    Early.run startPC (Memset.lend s a 4096 f) body bank =
      some ((if lo = j then finishPC else startPC),
        Memset.lend (advance s a (selected f j) j) a 4096 f) := by
  have good : bcond .BGEU (s.regs.get 21) (s.regs.get 23) = false := by
    rw [args.count,args.bound,bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt]
    change (j+1) % 2^64 < 513
    omega
  have ready : Args (tested (Memset.lend s a 4096 f) (selected f j)) a (j+1) lo :=
    ⟨args.count,args.lower,args.bound,args.cursor⟩
  refine Early.run_chain ?_ (resume bank ready pos hi)
  apply Instruction.link (ops := rv_ops% (rv_sites% snapshot [startPC,rv_pc% KA.unlockCursor [74]])) (by kernel_rfl)
  erw [branch (dest := rv_pc% KA.unlockCursor [101]) false
      (by decide +kernel) (by exact good) (by kernel_rfl),
    Segment.deref (Table.Enter.loaded region hi s.mem f) (by exact args.cursor),
    andi 1 (by exact leaf.1),
    branch (dest := stepPC) false (by decide +kernel) (by rfl) (by kernel_rfl),
    andi (selected f j &&& 14) (by rfl),
    branch (dest := stepPC) true (by decide +kernel) (by exact bne_iff_ne.mpr leaf.2)
      (by kernel_rfl)]
  rfl

theorem lowered (s : State) (a : PAddr) (j : Nat) : Post s (lowerCursor s a j) j := by
  refine ⟨rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨_,_,h₃,h₄,h₅,h₆⟩ := hk
  simp only [lowerCursor,State.set,RegMap.get,RegMap.set,
    ite_eq_right h₃,ite_eq_right h₄,ite_eq_right h₅,ite_eq_right h₆]

theorem advanced (s : State) (a pte : PAddr) (j : Nat) :
    Post s (advance s a pte j) j := by
  refine ⟨rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hk
  simp only [advance,lowerCursor,tested,State.set,RegMap.get,RegMap.set,
    ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₄,ite_eq_right h₅,ite_eq_right h₆]

theorem lowerArgs (args : Args s a (j+1) lo) (pos : lo < j) :
    Args (lowerCursor s a j) a j lo := by
  refine ⟨rfl,args.lower,args.bound,?_⟩
  change wordAt (direct a) j + (-8) = wordAt (direct a) (j-1)
  cases j with
  | zero => omega
  | succ i =>
    rw [wordAt_succ,BitVec.add_assoc]
    exact BitVec.add_zero _

theorem nextArgs (args : Args s a (j+1) lo) (pos : lo < j) (pte : PAddr) :
    Args (advance s a pte j) a j lo :=
  lowerArgs (s := tested s pte) ⟨args.count,args.lower,args.bound,args.cursor⟩ pos

end M0.Runtime.Kspace.Table.DirectMap.Release.Scan
