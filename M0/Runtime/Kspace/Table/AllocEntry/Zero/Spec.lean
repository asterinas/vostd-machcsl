import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Spec
import M0.Runtime.Kspace.Table.Lock.Spec

/-! A fresh child can be any mapped frame. The caller lends its
contents to the clear operation and gets a zero page back, separate
from the descriptor lock and all other state. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Zero
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Report (Word)

def prefixRows := code clear ++ Memset.rows
def lockRows := code lock ++ Table.Lock.rows
def rows := prefixRows ++ lockRows

structure Input (b : BootConfig) (s : State) (a sp : PAddr) (x : BitVec 32) : Prop where
  ready : Clear.Prepared b.ram s a sp
  frame : Slot.Frame b a
  word : Word s.mem (Table.Claim.flag b a) 4 x
  free : x &&& 255 = 0

structure Post (b : BootConfig) (s t : State) (a : PAddr) (x : BitVec 32) : Prop where
  one : t.regs.get 9 = 1
  result : t.regs.get 10 = Slot.va a 0
  slot : t.regs.get 21 = Slot.va a 0
  address : ((1 : PAddr) <<< 51) + t.regs.get 22 = a
  bias : t.regs.get 23 = Clear.delta
  keeps : ∀ k : BitVec 5, k ∉ [1,5,9,10,11,12,13,14,15,16,17,21,22,23] →
    t.regs.get k = s.regs.get k
  held : Word t.mem (Table.Claim.flag b a) 4 (x ^^^ 1)
  writes : Writes s.mem t.mem (Table.Claim.flag b a) 4

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (x : BitVec 32) (f : Bytes) :
    Binary.Contract GF where
  entry := claimReturn
  exitPC := lockReturn
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post b s t a x⌝ ∗ t.own cpu ∗ block a 4096 (fun _ => 0)

end M0.Runtime.Kspace.Table.AllocEntry.Zero
