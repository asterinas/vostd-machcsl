import M0.Runtime.Late.Rcu.Proof
import M0.Runtime.Late.Rcu.Monitor.Proof

/-! A run of SD instructions relative to a fixed stack pointer. The
registers and each immediate are decoded from the supplied rows. -/
namespace M0.Runtime.Late.Rcu.Spill
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

structure Slot where
  pc : PAddr
  row : Binary.Row
  reg : Binary.Reg
  off : BitVec 12

def Slot.addr (x : Slot) (sp : PAddr) := sp + x.off.signExtend 64

def code (xs : List Slot) : Binary.Code := xs.map fun x => (x.pc,x.row)

def run (sp : PAddr) (s : State) : List Slot → State
  | [] => s
  | x::xs => run sp (stored s (x.addr sp) x.reg) xs

def Linked (dst pc : PAddr) : List Slot → Prop
  | [] => pc = dst
  | x::xs => pc = x.pc ∧ Probe.Fetch x.pc ∧
    x.row.op.ast = .STORE (x.off,.Regidx x.reg,.Regidx 2,8) ∧
    Linked dst (x.row.npc x.pc) xs

def Space (xs : List Slot) (sp : PAddr) (m : Memory) : Prop :=
  ∀ x ∈ xs, Writable m (x.addr sp)

variable {s : State} {xs : List Slot} {sp dst pc : PAddr}

theorem registers (xs : List Slot) (sp : PAddr) (s : State) :
    (run sp s xs).regs = s.regs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem layout (xs : List Slot) (sp : PAddr) (s : State) :
    Shape s.mem (run sp s xs).mem := by
  induction xs generalizing s with
  | nil => exact Shape.refl _
  | cons x xs ih =>
    exact Shape.trans (Shape.put s.mem (phys (x.addr sp)) 8 (s.regs.get x.reg))
      (ih (stored s (x.addr sp) x.reg))

theorem keep {a : PAddr} {n : Nat} {v : BitVec (8*n)}
    (word : Report.Word s.mem a n v)
    (sep : ∀ x ∈ xs, apart (phys (x.addr sp)) 8 a n) :
    Report.Word (run sp s xs).mem a n v := by
  induction xs generalizing s with
  | nil => exact word
  | cons x xs ih =>
    have step := Writes.store s.mem (phys (x.addr sp)) 8 (s.regs.get x.reg)
    exact ih (s := stored s (x.addr sp) x.reg)
      (step.keep word (sep x (List.mem_cons_self ..)))
      (fun y hy => sep y (List.mem_cons_of_mem _ hy))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem prepend (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (linked : Linked dst pc xs) (stack : s.regs.get 2 = sp)
    (space : Space xs sp s.mem) {tail : Binary.Code} {stop : PAddr} {t : State}
    (rest : Binary.path phys K cpu c dst ((run sp s xs).own cpu) tail stop (t.own cpu)) :
    Binary.path phys K cpu c pc (s.own cpu) (code xs ++ tail) stop (t.own cpu) := by
  induction xs generalizing s pc with
  | nil =>
    rw [show pc = dst from linked]
    exact rest
  | cons x xs ih =>
    obtain ⟨rfl,fetch,ast,later⟩ := linked
    refine Probe.fetchStep hc a.toAccess fetch (i := x.row) (mid := x.row.npc x.pc)
      (store64 (s := s) hc a x.pc x.row x.reg x.off (x.addr sp)
        (space x (List.mem_cons_self ..)) ast (congrArg (· + _) stack)) ?_
    refine ih (s := stored s (x.addr sp) x.reg) later stack ?_ rest
    intro y hy
    exact Monitor.afterWrite (Writes.store s.mem (phys (x.addr sp)) 8 (s.regs.get x.reg))
      (space y (List.mem_cons_of_mem _ hy))

end M0.Runtime.Late.Rcu.Spill
