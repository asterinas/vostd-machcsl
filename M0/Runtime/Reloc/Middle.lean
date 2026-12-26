import M0.Runtime.Reloc.ArgBoot
import M0.Runtime.Reloc.Boot

/-! Separate the remaining execution obligation from the two checked
ends. The entry proof supplies the parser context. The exit proof
discovers and counts the usable processors before setting up AP memory. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc Metadata Iris

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}
    {route : Child.Route} {n m budget : Nat}

/-- Facts provided to a proof of the middle interval. The first field
identifies the actual state, including all previously untouched memory. -/
structure AtMemory (img : Image) (n : Nat) (t : State) : Prop where
  reached : program.run i.config.ram KA.nodeFind (i.commonStart img) (n+2063) =
    some (KA.fdtMemory,t)
  space : Allocation.Space i.config t.mem
  parser : ∃ s, Parser.Start i.config s ∧ s.regs.get 20 = 0 ∧ s.regs.get 21 = 1 ∧
    Parser.Ready i.config s.mem t
  context : Parser.Context i.config t.mem
  origin : ∃ st, Parser.Ready i.config (Reloc.Args.memory i img st) t

theorem atMemory (h : Suitable i.config) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) :
    ∃ t, i.AtMemory img n t := by
  obtain ⟨s,t,left,initial,len,ptr,right,ready,ctx,st,layout⟩ := i.memoryIterator h ok mapped hn trace
  have whole := Replay.Program.chain left right
  exact ⟨t,whole,(i.spaceCommon img (i.plan h).capacity).transport (Allocation.runShape whole),
    ⟨s,initial,len,ptr,ready⟩,ctx,st,layout ▸ ready⟩

def Middle (img : Image) (n m : Nat) : Prop :=
  ∀ t, i.AtMemory img n t → Snapshot.ReachedFrom KA.fdtMemory pa dt img i.config t m

/-- Only execute the middle, if using the executable checker. -/
theorem middleOfSearch
    (found : ∀ t, i.AtMemory img n t →
      Snapshot.searchFrom KA.fdtMemory pa dt img i.config t budget = some m) :
    i.Middle img n m := fun t initial => Snapshot.fromSearch initial.space (found t initial)

/-- Reuse the existing longer search as a regression check. This
implication needs no assumptions about deterministic progress of LR/SC. -/
theorem middleOfPrefix (h : Suitable i.config)
    (found : i.untilCpus img budget = some (n+2063+m)) :
    i.Middle img n m := by
  intro t initial
  exact (Snapshot.splitAt initial.reached).mp
    (Snapshot.search_sound (i.spaceCommon img (i.plan h).capacity) found)

theorem callFromMiddle (h : Suitable i.config) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (trace : Reloc.Args.Verified img dt n)
    (bridge : i.Middle img n m) (valid : route.valid img dt i.config.harts = true) :
    ∃ steps, AtCall i.config (i.commonStart img) (n+2063+m+steps) := by
  have bytes := (Bool.and_eq_true_iff.mp valid).2
  have hn : Fdt.word dt (Fdt.word dt 8) ≠ 4 := of_decide_eq_true (Bool.and_eq_true_iff.mp bytes).1
  obtain ⟨t,initial⟩ := i.atMemory h ok mapped hn trace
  exact i.callFromCpus h ok mapped ((Snapshot.splitAt initial.reached).mpr (bridge t initial)) valid

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootFromMiddle (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Suitable i.config)
    (trace : Reloc.Args.Verified img dt n) (bridge : i.Middle img n m)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ ap, i.bootTo k a img (i.formatPoint (GF := GF) k img (ap+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (ap+suffixBlocks i.config) count) ∧ i.CopiesFrom k img ap := by
  obtain ⟨_,call⟩ := i.callFromMiddle h (i.geometryFits h linked.tailLayout fits) args.mapped
    trace bridge valid
  exact ⟨_,i.bootFromCall k a args linked fits h call⟩

theorem supervisorFromMiddle (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + dt.size ≤ 2^39) (h : Suitable i.config)
    (trace : Reloc.Args.Verified img dt n) (bridge : i.Middle img n m)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ ap, i.supervisorTo k img (i.formatPoint (GF := GF) k img (ap+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (ap+suffixBlocks i.config) count) ∧ i.CopiesFrom k img ap := by
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) mapped
  obtain ⟨_,call⟩ := i.callFromMiddle h (i.geometryFits h linked.tailLayout fits) mapped
    trace bridge valid
  exact ⟨_,i.supervisorFromCall k linked fits reserved bound h call⟩

end M0.Runtime.Input
