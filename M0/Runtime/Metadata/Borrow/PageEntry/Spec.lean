import M0.Runtime.Metadata.Borrow.PageEntry.Code
import M0.Runtime.Metadata.Borrow.Encode.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! PteTrait.from_repr on the descriptor mapper's read/write global
leaf. The caller supplies the physical address, extension byte and
return PC. No assumption fixes the initial accessed or dirty bit. -/
namespace M0.Runtime.Metadata.Borrow.PageEntry
open MachCSL M0.Early M0.Mapped Allocation Iris Iris.BI
open PadIntegral (Read)
open Encode (localSP savedRA slot link scratch)

def enabled (ext : BitVec 8) := ext.setWidth 64 &&& 16 != 0
def bits (ad : Bool) : PAddr := if ad then 0xe7 else 0x27
def value (a : PAddr) (ext : BitVec 8) := Encode.pageBits a ||| bits (enabled ext)

structure Ready (s : State) (a : PAddr) (ext : BitVec 8) : Prop where
  tag : Read imageBank (Encode.saved s) (s.regs.get 10) 1 2
  cache : Read imageBank (Encode.saved s) (s.regs.get 10+1) 1 4
  perms : Read imageBank (Encode.saved s) (s.regs.get 10+2) 1 3
  extra : Read imageBank (Encode.saved s) (s.regs.get 10+3) 1 2
  page : Read imageBank (Encode.saved s) (s.regs.get 10+8) 8 a
  armed : Read imageBank (Encode.saved s) (KA.isaExtensions+16) 1 2
  isa : Read imageBank (Encode.saved s) (KA.isaExtensions+11) 1 ext
  check : Encode.guardMask &&& a = 0
  lo : legal (localSP s.regs) 8 imageBank = true
  hi : legal (savedRA s.regs) 8 imageBank = true
  localSlot : Has s.mem (slot s.regs) 8
  linkSlot : Has s.mem (link s.regs) 8
  contiguous : (link s.regs).toNat = (slot s.regs).toNat + 8

structure Post (s t : State) (a : PAddr) (ext : BitVec 8) : Prop where
  out : t.regs.get 10 = value a ext
  stack : t.regs.get 2 = s.regs.get 2
  ra : t.regs.get 1 = s.regs.get 1
  mem : t.mem = scratch s
  writes : Writes s.mem t.mem (slot s.regs) 16
  keep : ∀ i : BitVec 5, i ∉ [5,6,10,11,12,13,14,15,16,17] → t.regs.get i = s.regs.get i

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (ext : BitVec 8) : Binary.Contract GF where
  entry := Update.fromReprPC
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a ext⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.PageEntry
