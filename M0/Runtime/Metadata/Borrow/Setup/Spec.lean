import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Setup.Code
import M0.Runtime.Metadata.Borrow.Capture.Spec
import M0.Runtime.Metadata.Borrow.Stores

/-! The capture records hold pointers to the descriptor allocation
and the start of tracked RAM. Their values need not be known yet.
Both the closure and the stack can move. -/
namespace M0.Runtime.Metadata.Borrow.Setup
open MachCSL M0.Early Allocation Iris
open PadIntegral (Read)

def metaBase : PAddr := 0xffffe00000000000
def direct : PAddr := 0xffff800000000000
def ppnMask : PAddr := 0x00fffffffffff000
def indexMask : PAddr := 4088
def allocator := KA.allocator
def info := PcRel.upper (rv_next% Capture.setupPC [22]) KA.maxPaddr
def infoOffset := PcRel.lo12 (rv_next% Capture.setupPC [22]) KA.maxPaddr
def allocRef := KA.frameAllocatorRef
def limitRef := PcRel.upper (rv_next% Capture.setupPC [28]) KA.maxPaddr
def leafFlags : PAddr := 0x02030402

def first (r : RegMap) : Stores :=
  let sp := r.get 2
  [(sp+8,r.get 18),(sp+88,ppnMask),(sp+24,0x8000000000000),(sp+96,4095)]

def remaining (r : RegMap) (base start : PAddr) : Stores :=
  let sp := r.get 2
  [(sp+72,base),(sp+64,start),(sp+56,r.get 9 + direct),
   (sp+40,allocRef),(sp+32,limitRef),(sp+16,leafFlags),(sp+80,indexMask)]

def writes (r : RegMap) (base start : PAddr) := first r ++ remaining r base start

def locations (sp : PAddr) : List PAddr :=
  [sp+8,sp+88,sp+24,sp+96,sp+72,sp+64,sp+56,sp+40,sp+32,sp+16,sp+80]

def result (r : RegMap) :=
  let a := (((r.set 20 0).set 22 metaBase).set 23 direct).set 25 1
  let b := ((a.set 27 indexMask).set 9 info).set 21 allocator
  (b.set 11 limitRef).set 10 leafFlags

structure Ready (s : State) (base start : PAddr) : Prop where
  basePtr : Read imageBank s.mem (s.regs.get 8 + 8) 8 base
  startPtr : Read imageBank s.mem (s.regs.get 8 + 16) 8 start
  slots : CanStore s.mem (writes s.regs base start)
  distinct : ((s.regs.get 8 + 8) :: (s.regs.get 8 + 16) :: locations (s.regs.get 2)).Pairwise disjoint

structure Post (s t : State) (base start : PAddr) : Prop where
  regs : t.regs = result s.regs
  mem : t.mem = install s.mem (writes s.regs base start)
  saved : ∀ item ∈ writes s.regs base start, Read imageBank t.mem item.1 8 item.2
  shape : Shape s.mem t.mem
  keep : ∀ {a k v}, Report.Word s.mem a k v →
    (∀ p ∈ locations (s.regs.get 2), apart (physical p) 8 a k) → Report.Word t.mem a k v

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base start : PAddr) : Binary.Contract GF :=
  Segment.contract cpu Capture.setupPC loopPC sites s (fun t => Post s t base start)

end M0.Runtime.Metadata.Borrow.Setup
