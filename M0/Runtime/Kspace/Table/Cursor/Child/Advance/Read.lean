import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Check

/-! For an empty entry the earlier acquisition is reused. The guard
goes directly to the stack save, bypassing the lock function. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2700000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a child word old limit source lo hi : PAddr}
    {d i : Nat} {l : BitVec 8} {rank : PAddr}

open PadIntegral (branch move)
open Pool.Transfer.Caller (andi)
variable {bank : RamBank} {order : PAddr}

def atSlot (s : State) (a : PAddr) (i : Nat) :=
  ((s.set 12 (direct a)).set 13 (Enter.offset i)).set 12 (wordAt (direct a) i)

theorem locateRun (page : s.regs.get 9 = a) (base : s.regs.get 26 = direct 0)
    (idx : s.regs.get 18 = Enter.ord i) (bound : i < 512) :
    Early.run probePC s locate imageBank = some (Find.loadPC,atSlot s a i) := by
  have va : s.regs.get 9 + s.regs.get 26 = direct a := by
    rw [page,base,BitVec.add_comm]
    rfl
  apply Instruction.link (ops := rv_ops% locate) (by kernel_rfl)
  erw [Segment.add (direct a) (by exact va),
    Segment.shl (Enter.offset i) (by change s.regs.get 18 <<< 3 = _; rw [idx]; exact scale bound),
    Segment.add (wordAt (direct a) i)]
  rfl

def absent (s : State) := ((s.set 12 0).set 13 0).set 27 1
def retained (s : State) := (s.set 10 1).set 20 1

theorem absentRun (mapped : Memset.Region bank a 4096) (bound : i < 512)
    (addr : s.regs.get 12 = wordAt (direct a) i) (top : s.regs.get 20 = 2) :
    Early.run Find.loadPC (Memset.lend s a 4096 (fun _ => 0)) Find.read bank =
      some (blankPC,Memset.lend (absent s) a 4096 (fun _ => 0)) := by
  have pte := Enter.loaded mapped bound s.mem (fun _ => 0)
  rw [Enter.selectedZero] at pte
  apply Instruction.link (ops := rv_ops% Find.read) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.deref pte (by exact addr),
    andi 0 (by exact show (0 : PAddr) &&& 1 = 0 by decide +kernel),
    Steps.addi 1 (by change s.regs.get 20 + (-1) = _; rw [top]; rfl),Find.acquire,
    branch (dest := Find.branchPC) false (by decide +kernel) rfl (by kernel_rfl)]
  rfl

theorem blankRun (tag : s.regs.get 10 = 1) (depth : s.regs.get 27 = 1) :
    Early.run blankPC s blank imageBank = some (savePC,retained s) := by
  apply Instruction.link (ops := rv_ops% blank) (by kernel_rfl)
  erw [andi 1 (by change s.regs.get 10 &&& 1 = _; rw [tag]; rfl),move 1 (by exact depth),
    branch (dest := savePC) true (by decide +kernel) rfl (by kernel_rfl)]
  rfl

def again (s : State) (a lo hi : PAddr) :=
  retained (absent (atSlot (indexed (s.set 11 2) lo hi) a (slotAt 21 lo)))

theorem againChecked (s : State) (a lo hi : PAddr) :
    Checked s (again s a lo hi) lo true := by
  refine ⟨?_,rfl,fun _ => ⟨rfl,rfl⟩⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨i,j,l,m,n,p,q⟩ := hk
  simp only [again,retained,absent,atSlot,indexed,State.set,RegMap.get,RegMap.set,
    ite_eq_right i,ite_eq_right j,ite_eq_right l,ite_eq_right m,ite_eq_right n,ite_eq_right p,
    ite_eq_right q]

end M0.Runtime.Kspace.Table.Cursor.Child.Advance
