import M0.Runtime.Kspace.Table.Enter.Code
import M0.Runtime.Kspace.Table.Clear.Spec
import M0.Runtime.Kspace.Pool.Transfer.Layout

/-! The first root index is 256. The induction interface admits all
root indices and arbitrary page contents. The caller lends the page to
the load and recovers it intact on entry to alloc_if_none. -/
namespace M0.Runtime.Kspace.Table.Enter
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open Pool.Transfer (Slots)

def offset (i : Nat) := BitVec.ofNat 64 (8 * i)
def ord (i : Nat) := BitVec.ofNat 64 i
def selected (f : Bytes) (i : Nat) : PAddr := Early.read f (8 * i) 8

structure Layout (sp : PAddr) : Prop where
  root : Slots.valid sp
  parent : Slots.valid (sp+8)
  pte : Slots.valid (sp+16)
  index : Slots.valid (sp+24)
  first : (physical (sp+8)).toNat = (physical sp).toNat + 8
  second : (physical (sp+16)).toNat = (physical sp).toNat + 16
  third : (physical (sp+24)).toNat = (physical sp).toNat + 24

structure Ready (s : State) (a sp : PAddr) : Prop where
  stack : s.regs.get 2 = sp
  descriptor : s.regs.get 10 = Slot.va a 0
  delta : s.regs.get 18 = Clear.delta
  one : s.regs.get 19 = 1
  layout : Layout sp
  space : Walk.StackSpace s.mem

structure Live (s : State) (a sp : PAddr) (i : Nat) : Prop where
  stack : s.regs.get 2 = sp
  delta : s.regs.get 18 = Clear.delta
  one : s.regs.get 19 = 1
  counter : s.regs.get 20 = ord i
  shift : s.regs.get 21 = offset i
  ptr : s.regs.get 22 = sp
  limit : s.regs.get 23 = 512
  frame : Read imageBank s.mem sp 8 (Slot.va a 0)
  layout : Layout sp
  space : Walk.StackSpace s.mem

structure Input (s : State) (root sp : PAddr) (idx : Nat) (value : PAddr) : Prop where
  stack : s.regs.get 2 = sp
  arg : s.regs.get 10 = sp + 8
  frame : Read imageBank s.mem sp 8 (Slot.va root 0)
  parent : Read imageBank s.mem (sp+8) 8 sp
  pte : Read imageBank s.mem (sp+16) 8 value
  index : Read imageBank s.mem (sp+24) 8 (ord idx)
  bound : idx < 512

structure Args (s : State) (root sp : PAddr) (idx : Nat) (value : PAddr) : Prop
    extends Input s root sp idx value where
  token : s.regs.get 11 = sp + 39
  location : s.regs.get 12 = s.regs.get 9
  ra : s.regs.get 1 = resumePC

structure Post (s t : State) (a sp : PAddr) (i : Nat) (value : PAddr) : Prop where
  args : Args t a sp i value
  live : Live t a sp i
  writes : Writes s.mem t.mem (physical sp) 32
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,20,21,22,23] → t.regs.get k = s.regs.get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a sp : PAddr) (f : Bytes) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t a sp 256 (selected f 256)⌝ ∗ t.own cpu ∗ block a 4096 f

end M0.Runtime.Kspace.Table.Enter
