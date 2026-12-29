import M0.Code.Advance
import M0.Runtime.Allocation.Bytes

/-! Both epilogues of copy_bsp_for_ap reload the same ten saved
registers. The multi-hart path tail-calls Once after restoring sp. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

def resume := rv_pc% KA.ostdInit [40]
def slow := rv_pc% KA.copyBsp [137]

namespace Stack

def loads (bank : RamBank) (finish : Cont) :
    PAddr → List (Reg × BitVec 12) → Cont
  | _, [] => finish
  | pc, c :: cs => fun s => if s.1 = pc then
      (Act.run pc (pc+2) s.2 (.load .ld c.1 2 c.2) bank).bind (loads bank finish (pc+2) cs)
    else none

def restore (old r : RegMap) (xs : List (Reg × BitVec 12)) :=
  xs.foldl (fun q c => q.set c.1 (old.get c.1)) r

variable {b : BootConfig} {r old : RegMap} {m t : Memory}

theorem restored {allowHigh : Bool} (p : Plan b allowHigh) (sp : r.get 2 = callerSP) (finish : Cont) (pc : PAddr)
    (xs : List (Reg × BitVec 12)) (ok : ∀ c ∈ xs, valid c.2 ∧ c.1 ≠ 0 ∧ c.1 ≠ 2)
    (slots : Slots old m xs) :
    loads b.ram finish pc xs (pc,⟨r,m⟩) =
      finish (pc + BitVec.ofNat 64 (xs.length * 2),⟨restore old r xs,m⟩) := by
  induction xs generalizing pc r with
  | nil => simp [loads,restore]
  | cons c xs ih =>
    obtain ⟨⟨legal,_⟩, nz, ne⟩ := ok c List.mem_cons_self
    have step := load (op := .ld) (r := r) (rs := 2) (d := c.1) (k := c.2)
      (pc := pc) (npc := pc+2) (congrArg (· + BitVec.signExtend 64 c.2) sp) rfl
      (p.legal _ 8 legal) (slots c List.mem_cons_self) nz
    have stack : (r.set c.1 (old.get c.1)).get 2 = callerSP := by
      change (r.set c.1 (old.get c.1)) 2 = callerSP
      rw [RegMap.set_other _ _ _ _ (Ne.symm ne)]
      exact sp
    simp only [loads,ite_true,step,Option.bind_some]
    refine (ih stack (pc+2) (fun d hd => ok _ (List.mem_cons_of_mem _ hd))
      (fun d hd => slots _ (List.mem_cons_of_mem _ hd))).trans ?_
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ 2,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

private theorem ok : ∀ c ∈ stackRegs, valid c.2 ∧ c.1 ≠ 0 ∧ c.1 ≠ 2 := by
  simp only [stackRegs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

theorem Restores.keep {bytes : Nat} (h : Restores old m) (w : Changes m t bytes) :
    Restores old t := by
  intro c hc
  obtain ⟨_,⟨i,hi⟩,eq⟩ := valid_regs c hc
  have loc : address c = wordAt framePA i := eq
  have a : framePA.toNat < 2^32 := by decide +kernel
  have addr := wordAt_eq (a := framePA) (i := i) (by omega)
  have bounds : framePA.toNat + 80 ≤ Input.Tail.apPA.toNat ∧
      savedPC.toNat + 8 ≤ framePA.toNat ∧ framePA.toNat + 80 ≤ Report.alloc.toNat ∧
      framePA.toNat + 80 ≤ bump.toNat := by decide +kernel
  apply w.keep (h c hc)
  all_goals simp only [loc,apart]
  all_goals omega

def pop (old r : RegMap) :=
  (restore (old.set 2 callerSP) r stackRegs).set 2 KernelInit.linked.second

theorem single {allowHigh : Bool} (p : Plan b allowHigh) (sp : r.get 2 = callerSP) (ra : old.get 1 = resume)
    (slots : Restores old m) :
    program.step b.ram skipPC ⟨r,m⟩ = some (resume,⟨pop old r,m⟩) := by
  have eq : program.step b.ram skipPC ⟨r,m⟩ =
      loads b.ram (suffixRun copyBsp_at84 10 b.ram) skipPC stackRegs (skipPC, ⟨r,m⟩) := by kernel_rfl
  have endStep : suffixRun copyBsp_at84 10 b.ram ((rv_next% skipPC [10]),
      ⟨restore (old.set 2 callerSP) (r.set 2 callerSP) stackRegs,m⟩) =
      some (withWord (old.get 1) (fun x => jumpPc (x + 0#64)),⟨pop old (r.set 2 callerSP),m⟩) := by
    kernel_rfl
  rw [set_known _ _ _ sp,withWord_eq, BitVec.add_zero,ra] at endStep
  exact eq.trans ((restored p sp _ _ _ ok slots).trans endStep)

def onceRegs (b : BootConfig) (r : RegMap) :=
  (((r.set 10 (PcRel.upper slow cpuLocalStorages)).set 10 cpuLocalStorages).set 11
    (direct (table b))).set 12 (apCount b)

def tailCall (b : BootConfig) (old r : RegMap) :=
  (pop old (onceRegs b r)).set 6 (PcRel.upper (rv_next% slow [15]) KA.apOnce)

theorem multi {allowHigh : Bool} (p : Plan b allowHigh) (h : LoopRegs b (b.harts-1) r) (slots : Restores old m) :
    program.step b.ram slow ⟨r,m⟩ = some (apOnceStart,⟨tailCall b old r,m⟩) := by
  have eq : program.step b.ram slow ⟨r,m⟩ =
      let s := (((r.set 10 (PcRel.upper slow cpuLocalStorages)).set 10 cpuLocalStorages).set 11
        (applyWord (· + ·) 0#64 (r.get 9))).set 12 (applyWord (· + ·) 0#64 (r.get 8))
      loads b.ram (suffixRun copyBsp_at137 14 b.ram) ((rv_next% slow [4])) stackRegs ((rv_next% slow [4]), ⟨s,m⟩) := by
    kernel_rfl
  have endStep : suffixRun copyBsp_at137 14 b.ram ((rv_next% slow [14]),
      ⟨restore (old.set 2 callerSP) (onceRegs b (r.set 2 callerSP)) stackRegs,m⟩) =
      some (apOnceStart,⟨tailCall b old (r.set 2 callerSP),m⟩) := by
    kernel_rfl
  rw [set_known _ _ _ h.sp] at endStep
  simp only [applyWord_eq,BitVec.zero_add,h.count,h.tablePtr] at eq
  exact eq.trans ((restored p (r := onceRegs b r) h.sp _ _ _ ok slots).trans endStep)

end Stack
end M0.Runtime.Allocation
