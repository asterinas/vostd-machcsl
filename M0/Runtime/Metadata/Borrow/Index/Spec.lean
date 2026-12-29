import M0.Runtime.Metadata.Borrow.Index.Code
import M0.Runtime.Metadata.Borrow.Setup.Spec

/-! Each page number gives a descriptor virtual address and a byte
offset in the root. This step is independent of the contents of the PTE. -/
namespace M0.Runtime.Metadata.Borrow.Index
open MachCSL M0.Early Allocation Iris
open PadIntegral (Read)

def delta (i : PAddr) := i <<< 12
def target (i start : PAddr) :=
  delta i + Setup.metaBase + ((start >>> 12) <<< 6)
def offset (i start : PAddr) := (target i start >>> 36) &&& Setup.indexMask
def cursor (i start root : PAddr) := offset i start + (root + Setup.direct)

def result (r : RegMap) (start root : PAddr) :=
  let i := r.get 20
  let t := (r.set 19 (delta i)).set 18 (target i start)
  (t.set 10 (root + Setup.direct)).set 26 (cursor i start root)

structure Ready (s : State) (p start root : PAddr) : Prop where
  ptr : Read imageBank s.mem (s.regs.get 2 + 64) 8 p
  tracked : Read imageBank s.mem p 8 start
  linear : Read imageBank s.mem (s.regs.get 2 + 56) 8 (root + Setup.direct)
  window : s.regs.get 22 = Setup.metaBase
  mask : s.regs.get 27 = Setup.indexMask

structure Post (s t : State) (start root : PAddr) : Prop where
  regs : t.regs = result s.regs start root
  mem : t.mem = s.mem
  index : t.regs.get 20 = s.regs.get 20
  addend : t.regs.get 19 = delta (s.regs.get 20)
  address : t.regs.get 18 = target (s.regs.get 20) start
  slot : t.regs.get 26 = cursor (s.regs.get 20) start root

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (start root : PAddr) : Binary.Contract GF :=
  Segment.contract cpu Setup.loopPC loadPC sites s (fun t => Post s t start root)

end M0.Runtime.Metadata.Borrow.Index
