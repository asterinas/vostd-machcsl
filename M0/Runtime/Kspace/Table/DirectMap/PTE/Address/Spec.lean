import M0.Runtime.Kspace.Table.DirectMap.PTE.Address.Code
import M0.Runtime.Kspace.Table.AllocEntry.Install.Spec
import M0.Runtime.Metadata.Scan.Route

/-! Parameterize by the page, the index and the encoded value
already in x10. The guard and the mutable Entry can be at different
addresses at each call. The later store needs the page bound. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Address
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t u : State} {i : Nat} {a : PAddr}

structure Ready (s : State) (a : PAddr) (i : Nat) : Prop where
  guard : Read imageBank s.mem (s.regs.get 9) 8 (Slot.va a 0)
  index : Read imageBank s.mem (s.regs.get 8 + 16) 8 (Table.Enter.ord i)
  copy : legal (s.regs.get 8 + 8) 8 imageBank = true
  slot : Has s.mem (physical (s.regs.get 8 + 8)) 8
  aligned : a.toNat % 4096 = 0

structure Post (s t : State) (a : PAddr) (i : Nat) : Prop where
  address : t.regs.get 11 = direct (wordAt a i)
  value : t.regs.get 10 = s.regs.get 10
  keeps : ∀ k : BitVec 5, k ∉ [11,12,13] → t.regs.get k = s.regs.get k
  copy : Read imageBank t.mem (s.regs.get 8 + 8) 8 (s.regs.get 10)
  writes : Writes s.mem t.mem (physical (s.regs.get 8 + 8)) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (i : Nat) : Binary.Contract GF :=
  Borrow.Segment.contract cpu entry storePC sites s (fun t => Post s t a i)

end M0.Runtime.Kspace.Table.DirectMap.PTE.Address
