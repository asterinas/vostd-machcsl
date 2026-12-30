import M0.Runtime.Kspace.Pool.Choose.Link
import M0.Runtime.Kspace.Pool.Fallback.Link

/-! The first caller acquires the allocator and chooses a block.
Keep the search boundary explicit, since the intact free-list
invariant is needed just before the first mutation. -/
namespace M0.Runtime.Kspace.Pool.Choose
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Picked (b : BootConfig) (m : Lists.Model) (req : Nat) (x u t : State) : Prop where
  trace : ∃ r, Ready b m req u r ∧
    (∀ k ∈ [2,3,8,9,18,19,20,21,22,23,24,25,26,27], r.get k = x.regs.get k) ∧
    Post b m req u r t

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {m : Lists.Model} {req : Nat} {x : State}

theorem fromMiss (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Fallback.Ready b m req x) (bytes : x.regs.get 8 = Buddy.size req) :
    ∃ u t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Fallback.entry (x.own cpu)
      (Fallback.rows ++ rows) (exitPC m req) (t.own cpu) ∧
      Fallback.Post m req x u ∧ Picked b m req x u t := by
  obtain ⟨u,first,lookup⟩ := Fallback.run cpu hc bank (Tree.access cpu hc b rsw) p h
  obtain ⟨r,hr,keep⟩ := ready p h bytes lookup
  obtain ⟨t,second,done⟩ := run (rsw := rsw) cpu hc bank p cov ram hr
  exact ⟨u,t,first.append second,lookup,⟨r,hr,keep,done⟩⟩

end M0.Runtime.Kspace.Pool.Choose
