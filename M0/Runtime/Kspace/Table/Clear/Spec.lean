import M0.Runtime.Kspace.Table.Clear.Code
import M0.Runtime.Metadata.Borrow.Slot.Spec
import M0.Runtime.PadIntegral.Steps

/-! A fresh table may already be in the machine memory, or supplied
as a separate page in the caller's separation-logic assertion.
The descriptor address and result slots are the only required reads. -/
namespace M0.Runtime.Kspace.Table.Clear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open Report (Word)

def delta : PAddr := 15 <<< 47

structure Args (s : State) (a sp : PAddr) : Prop where
  stack : s.regs.get 2 = sp
  tag : Read imageBank s.mem (sp+8) 1 0
  slot : Read imageBank s.mem (sp+16) 8 (Slot.va a 0)

structure Prepared (bank : RamBank) (s : State) (a sp : PAddr) : Prop
    extends Args s a sp where
  region : Memset.Region bank a 4096
  aligned : a.toNat % 4096 = 0

structure Ready (bank : RamBank) (s : State) (a sp : PAddr) : Prop
    extends Prepared bank s a sp where
  space : Memset.Space s.mem a 4096

structure Registers (s t : State) (a : PAddr) : Prop where
  ra : t.regs.get 1 = exitPC
  descriptor : t.regs.get 8 = Slot.va a 0
  delta : t.regs.get 18 = Clear.delta
  payload : t.regs.get 10 = direct a
  keep : ∀ k : BitVec 5, k ∉ [1,8,10,11,12,13,14,15,16,18] →
    t.regs.get k = s.regs.get k

structure Post (s t : State) (a : PAddr) : Prop extends Registers s t a where
  writes : Writes s.mem t.mem a 4096
  zero : ∀ i, i < 512 → Word t.mem (wordAt a i) 8 0

structure Isolated (s t : State) (a : PAddr) : Prop extends Registers s t a where
  mem : t.mem = s.mem

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (s : State) (a : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a⌝ ∗ t.own cpu

def isolatedContract (cpu : CPU) (s : State) (a : PAddr) (f : Bytes) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Isolated s t a⌝ ∗ t.own cpu ∗ block a 4096 (fun _ => 0)

end M0.Runtime.Kspace.Table.Clear
