import M0.Runtime.Metadata.Join

/-! Decidable preconditions at ostd::init's AP call. These test data
and registers only. The table clearing loop, allocations, every copy,
Once publication, extrema scans and log call are proved separately. -/

namespace M0.Runtime
open M0.Regions.Normalize
open MachCSL LeanRV64D M0.Early M0.Rust.PostFdt M0.Runtime.Report

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace Allocation

instance (b : BootConfig) (m : Memory) : Decidable (Contents b m) := by
  apply decidable_of_iff
    (Word m alloc 4 0 ∧
     Word m (alloc+8) 8 1 ∧
     Word m (alloc+0x10) 8 (table b) ∧
     Word m (alloc+0x18) 8 (Pools.lowEnd (layoutFor b)) ∧
     Word m (alloc+0x20) 8 (Pools.highStart (layoutFor b)) ∧
     Word m (alloc+0x28) 8 (Pools.highEnd (layoutFor b)) ∧
     Word m bump 8 (table b) ∧
     Word m (alloc+0x38) 8 (Pools.highStart (layoutFor b)) ∧
     Word m storages 8 0 ∧
     Word m (storages+8) 8 0 ∧
     Word m flag 4 0 ∧
     Word m (wordAt sourcePA apHartWord) 8 0xffffffff00000000 ∧
     Word m (wordAt sourcePA flushWord) 8 8 ∧
     Word m current 4 0)
  · constructor <;> rintro ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13⟩ <;>
      exact ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13⟩

instance (b : BootConfig) (m : Memory) : Decidable (Fixed b m) := by
  apply decidable_of_iff
    (Word m globalPA 8 (Rust.linearVA b.dtb) ∧
     Word m (globalPA+8) 8 b.blobBytes ∧
     Word m oncePA 4 2 ∧
     Word m earlyPA 4 2 ∧
     Word m (KA.highPA KA.isaExtensions + 16) 4 2 ∧
     Word m (KA.highPA KA.logState) 8 2 ∧
     Word m Rust.serialPA 4 2 ∧
     Word m Logger.logPA 1 8 ∧
     Word m (Logger.logPA + 24) 1 0)
  · constructor <;> rintro ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8⟩ <;>
      exact ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8⟩

end Allocation

namespace Metadata

instance (b : BootConfig) (s : State) : Decidable (Arguments b s) := by
  letI : Decidable (bootGP s.regs) := by unfold bootGP; infer_instance
  apply decidable_of_iff
    (s.regs.get 2 = KernelInit.linked.second ∧
     bootGP s.regs ∧
     BitVec.extractLsb' 0 32 (s.regs.get 8) = Allocation.harts b ∧
     Allocation.Contents b s.mem ∧
     Allocation.Fixed b s.mem ∧
     Report.Regions b s.mem)
  · constructor <;> rintro ⟨x0,x1,x2,x3,x4,x5⟩ <;>
      exact ⟨x0,x1,x2,x3,x4,x5⟩

theorem Arguments.simulate {b : BootConfig} {s t : State} (R : Simulation)
    (rel : R.holds s t) (args : Arguments b s) : Arguments b t := by
  have lift {a : PAddr} {n : Nat} {v : BitVec (8*n)} :
      Word s.mem a n v → Word t.mem a n v := R.word rel.2
  refine ⟨?_,?_,?_,?_,?_,R.regions rel.2 args.regions⟩
  · rw [← rel.1]; exact args.stack
  · rw [← rel.1]; exact args.gp
  · rw [← rel.1]; exact args.harts
  · obtain ⟨a,c,d,e,f,g,h,i,j,k,l,m,n,o⟩ := args.contents
    exact ⟨lift a,lift c,lift d,lift e,lift f,lift g,lift h,lift i,lift j,
      lift k,lift l,lift m,lift n,lift o⟩
  · obtain ⟨a,c,d,e,f,g,h,i,j⟩ := args.fixed
    exact ⟨lift a,lift c,lift d,lift e,lift f,lift g,lift h,lift i,lift j⟩

end Metadata
end M0.Runtime
