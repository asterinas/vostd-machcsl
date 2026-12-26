import M0.Runtime.Reloc.Ram

/-! From each supported entry to the first stored RAM record. A
continuation at the reservation query suffices to recover the full
formatting-point result for the selected boot hart. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc Metadata Iris

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}
    {route : Child.Route} {n m : Nat}

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootReservations (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Suitable i.config) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt = true) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.reservations (n+2063+2572)) := by
  obtain ⟨_,post⟩ := i.atReservations h (i.geometryFits h linked.tailLayout fits)
    args.mapped hn trace cert
  obtain ⟨_,actual⟩ := i.commonSegment k h post.reached
  exact i.bootSegment k a args linked fits (i.plan h).capacity actual

theorem supervisorReservations (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + dt.size ≤ 2^39) (h : Suitable i.config) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt = true) :
    i.supervisorTo k img (i.segmentPoint (GF := GF) k img KA.reservations (n+2063+2572)) := by
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) mapped
  obtain ⟨_,post⟩ := i.atReservations h (i.geometryFits h linked.tailLayout fits)
    mapped hn trace cert
  obtain ⟨_,actual⟩ := i.commonSegment k h post.reached
  exact i.supervisorSegment k linked fits reserved bound (i.plan h).capacity actual

theorem bootFromRAM (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Suitable i.config)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt = true)
    (bridge : i.AfterRAM img n m)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ ap, i.bootTo k a img (i.formatPoint (GF := GF) k img (ap+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (ap+suffixBlocks i.config) count) ∧ i.CopiesFrom k img ap := by
  have hn : Fdt.word dt (Fdt.word dt 8) ≠ 4 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).2).1
  have mid := i.middleOfRAM h (i.geometryFits h linked.tailLayout fits) args.mapped hn cert bridge
  exact i.bootFromMiddle k a args linked fits h trace mid valid

theorem supervisorFromRAM (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + dt.size ≤ 2^39) (h : Suitable i.config)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt = true)
    (bridge : i.AfterRAM img n m)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ ap, i.supervisorTo k img (i.formatPoint (GF := GF) k img (ap+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (ap+suffixBlocks i.config) count) ∧ i.CopiesFrom k img ap := by
  have hn : Fdt.word dt (Fdt.word dt 8) ≠ 4 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).2).1
  have mid := i.middleOfRAM h (i.geometryFits h linked.tailLayout fits) mapped hn cert bridge
  exact i.supervisorFromMiddle k linked fits reserved mapped h trace mid valid

end M0.Runtime.Input
