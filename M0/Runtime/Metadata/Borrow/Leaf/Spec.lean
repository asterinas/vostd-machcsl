import M0.Runtime.Metadata.Borrow.Leaf.Code
import M0.Runtime.Metadata.Borrow.PageEntry.Spec
import M0.Runtime.Metadata.Borrow.Install.Spec
import M0.Runtime.Metadata.Borrow.Setup.Spec

/-! One iteration writes a previously absent descriptor leaf, then
compares the incremented index with the saved loop bound. The extension
word is an input so both ISA policies remain visible in the PTE. -/
namespace M0.Runtime.Metadata.Borrow.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Unwind (rootSP)
open PadIntegral (Read)
open Iris Iris.BI

def byte (word : PAddr) := nthByte (n := 8) word 3
def encoded (a word : PAddr) := PageEntry.value a (byte word)
def dest (i n : PAddr) := if i+1 == n then done else Setup.loopPC

structure Ready (bank : RamBank) (s : State) (a pa n word : PAddr) : Prop where
  sp : s.regs.get 2 = rootSP
  space : Walk.StackSpace s.mem
  flags : Read imageBank s.mem (rootSP+16) 8 Setup.leafFlags
  pages : Read imageBank s.mem (rootSP+48) 8 n
  address : s.regs.get 19 + s.regs.get 24 = a
  check : Encode.guardMask &&& a = 0
  access : legal (s.regs.get 8) 8 bank = true
  addr : physical (s.regs.get 8) = pa
  armed : Report.Word s.mem (KA.highPA KA.isaExtensions+16) 4 2
  isa : Report.Word s.mem (KA.highPA KA.isaExtensions+8) 8 word

structure Post (s t : State) (a n : PAddr) : Prop where
  index : t.regs.get 20 = s.regs.get 20 + 1
  address : t.regs.get 19 = a
  count : t.regs.get 10 = n
  keeps : ∀ i : BitVec 5, i ∉ [1,5,6,10,11,12,13,14,15,16,17,19,20] →
    t.regs.get i = s.regs.get i
  space : Walk.StackSpace t.mem
  sp : t.regs.get 2 = rootSP
  trace : ∃ m, Writes s.mem m (physical (rootSP+104)) 16 ∧
    Writes m t.mem (physical (rootSP+(-16))) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a pa n word : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := dest (s.regs.get 20) n
  code := rows
  pre := iprop(s.own cpu ∗ bytesPointsTo pa 8 (DFrac.own 1) 0)
  post := iprop(∃ t : State, ⌜Post s t a n⌝ ∗ t.own cpu ∗
    bytesPointsTo pa 8 (DFrac.own 1) (encoded a word))

end M0.Runtime.Metadata.Borrow.Leaf
