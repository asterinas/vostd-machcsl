import M0.Runtime.Metadata.Borrow.Skip.Code
import M0.Runtime.Metadata.Borrow.Walk.Spec

/-! A PTE whose low nibble differs from one cannot take the recursive
branch. The caller supplies the selected word and the page limit. -/
namespace M0.Runtime.Metadata.Borrow.Skip
open MachCSL LeanRV64D M0.Early M0.Mapped Iris Iris.BI
open Walk (loadPC)

def address (s : State) := physical (s.regs.get 19)

def advance (s : State) (pte : PAddr) : State :=
  ⟨((s.regs.set 10 pte).set 11 (pte &&& 15)).set 19 (s.regs.get 19 + 8),s.mem⟩

structure Ready (bank : RamBank) (s : State) (pte : PAddr) : Prop where
  access : legal (s.regs.get 19) 8 bank = true
  mask : s.regs.get 21 = 1
  skip : pte &&& 15 ≠ 1
  more : s.regs.get 19 + 8 ≠ s.regs.get 20

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (pte : PAddr) : Binary.Contract GF where
  entry := loadPC
  exitPC := loadPC
  code := rows
  pre := iprop(s.own cpu ∗ bytesPointsTo (address s) 8 (DFrac.own 1) pte)
  post := iprop((advance s pte).own cpu ∗ bytesPointsTo (address s) 8 (DFrac.own 1) pte)

end M0.Runtime.Metadata.Borrow.Skip
