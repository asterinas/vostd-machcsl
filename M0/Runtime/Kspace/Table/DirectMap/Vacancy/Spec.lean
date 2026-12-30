import M0.Runtime.Kspace.Table.DirectMap.Vacancy.Code
import M0.Runtime.Kspace.Table.Enter.Proof

/-! The argument is a three-word stack entry. Its parent is an
indirect pointer into the caller's guard array, independent of SP. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Vacancy
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)

structure Ready (s : State) (a sp guard : PAddr) (i : Nat) : Prop where
  stack : s.regs.get 2 = sp
  address : s.regs.get 12 = wordAt (direct a) i
  handle : s.regs.get 13 = guard
  index : s.regs.get 15 = Table.Enter.ord i
  layout : Table.Enter.Layout sp
  space : Walk.StackSpace s.mem
  bound : i < 512

structure Post (s t : State) (sp guard : PAddr) (i : Nat) (v : PAddr) : Prop where
  stack : t.regs.get 2 = sp
  arg : t.regs.get 10 = sp
  token : t.regs.get 11 = s.regs.get 18
  location : t.regs.get 12 = s.regs.get 19
  ra : t.regs.get 1 = resumePC
  parent : Read imageBank t.mem sp 8 (guard+8)
  pte : Read imageBank t.mem (sp+8) 8 v
  index : Read imageBank t.mem (sp+16) 8 (Table.Enter.ord i)
  writes : Writes s.mem t.mem (physical sp) 24
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13,14] → t.regs.get k = s.regs.get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a sp guard : PAddr) (i : Nat) (f : Bytes) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t sp guard i (Table.Enter.selected f i)⌝ ∗
    t.own cpu ∗ block a 4096 f

end M0.Runtime.Kspace.Table.DirectMap.Vacancy
