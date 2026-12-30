import M0.Runtime.Kspace.Table.Enter.Spec
import M0.Runtime.Kspace.Table.Unlock.Spec

/-! The caller branches on the Option discriminant. Some releases the
child and advances both root indices. None enters the checked panic
stub and stops at Option::unwrap_failed. -/
namespace M0.Runtime.Kspace.Table.Advance
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris

def entry := Enter.resumePC
def somePC := rv_pc% KA.newKernelTable [74]
def donePC := rv_pc% KA.newKernelTable [79]
def nonePC := rv_pc% KA.newKernelTable [96]
def panicPC := rv_pc% KA.newKernelTable [98]
def failPC := KA.unwrapFailed
def nextPC (i : Nat) : PAddr := if i+1 < 512 then Enter.loopPC else donePC

def test := rv_sites% KA.tableLoopSnapshot [entry,somePC]
def increment := rv_sites% KA.tableLoopSnapshot [somePC,Unlock.entry .child]
def back := rv_sites% KA.tableLoopSnapshot [Unlock.exitPC .child,donePC]
def panic := rv_sites% KA.tableLoopSnapshot [nonePC,rv_pc% KA.newKernelTable [100]]
def rows := code (test ++ increment) ++ Unlock.rows .child ++ code back
def failed := code (test ++ panic)
def allRows := rows ++ code panic

theorem size : allRows.length = 10 ∧ (allRows.map Prod.fst).Nodup := by decide +kernel

structure Ready (b : BootConfig) (s : State) (a sp : PAddr) (i : Nat) (child : PAddr) : Prop where
  live : Enter.Live s a sp i
  bound : i < 512
  tag : s.regs.get 10 = 1
  guard : Unlock.Ready b s child .child

structure Post (b : BootConfig) (s t : State) (a sp : PAddr) (i : Nat) (child : PAddr) : Prop where
  live : Enter.Live t a sp (i+1)
  unlocked : Report.Word t.mem (Unlock.flag b child) 1 0
  writes : Writes s.mem t.mem (Unlock.flag b child) 1
  keeps : ∀ k : BitVec 5, k ∉ [20,21] → t.regs.get k = s.regs.get k

structure Failed (s t : State) : Prop where
  mem : t.mem = s.mem
  keeps : ∀ k : BitVec 5, k ∉ [1,10] → t.regs.get k = s.regs.get k
  location : t.regs.get 10 = nonePC + 0x20d28

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a sp : PAddr) (i : Nat) (child : PAddr) :
    Binary.Contract GF where
  entry := entry
  exitPC := nextPC i
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a sp i child⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Advance
