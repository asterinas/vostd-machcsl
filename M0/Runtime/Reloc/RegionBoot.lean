import M0.Runtime.Reloc.Regions

/-! From reset or supervisor entry to the published six-region table.
The remaining path condition for the formatting theorem starts at
CPU extension initialization. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc Metadata Iris

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}
    {route : Child.Route} {n m x y : Nat}

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootRegions (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Suitable i.config) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt = true)
    (tables : Reserve.Verified img dt x y) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.extensionInit (regionBlocks n x y)) ∧
      i.RegionResult k img (regionBlocks n x y) := by
  have post := i.regionResult k h (i.geometryFits h linked.tailLayout fits) args.mapped hn trace cert tables
  refine ⟨?_,post⟩
  obtain ⟨_,actual,_⟩ := post
  exact i.bootSegment k a args linked fits (i.plan h).capacity actual

theorem supervisorRegions (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + dt.size ≤ 2^39) (h : Suitable i.config) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt = true)
    (tables : Reserve.Verified img dt x y) :
    i.supervisorTo k img (i.segmentPoint (GF := GF) k img KA.extensionInit (regionBlocks n x y)) ∧
      i.RegionResult k img (regionBlocks n x y) := by
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) mapped
  have post := i.regionResult k h (i.geometryFits h linked.tailLayout fits) mapped hn trace cert tables
  refine ⟨?_,post⟩
  obtain ⟨_,actual,_⟩ := post
  exact i.supervisorSegment k linked fits reserved bound (i.plan h).capacity actual

theorem bootFromRegions (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Suitable i.config)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt = true)
    (tables : Reserve.Verified img dt x y) (bridge : i.AfterRegions img (regionBlocks n x y) m)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ ap, i.bootTo k a img (i.formatPoint (GF := GF) k img (ap+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (ap+suffixBlocks i.config) count) ∧ i.CopiesFrom k img ap := by
  obtain ⟨_,call⟩ := i.callFromRegions h (i.geometryFits h linked.tailLayout fits) args.mapped
    trace cert tables bridge valid
  exact ⟨_,i.bootFromCall k a args linked fits h call⟩

theorem supervisorFromRegions (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + dt.size ≤ 2^39) (h : Suitable i.config)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt = true)
    (tables : Reserve.Verified img dt x y) (bridge : i.AfterRegions img (regionBlocks n x y) m)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ ap, i.supervisorTo k img (i.formatPoint (GF := GF) k img (ap+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (ap+suffixBlocks i.config) count) ∧ i.CopiesFrom k img ap := by
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) mapped
  obtain ⟨_,call⟩ := i.callFromRegions h (i.geometryFits h linked.tailLayout fits) mapped
    trace cert tables bridge valid
  exact ⟨_,i.supervisorFromCall k linked fits reserved bound h call⟩

end M0.Runtime.Input
