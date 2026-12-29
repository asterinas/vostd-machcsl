import M0.Runtime.Metadata.Mark.Loop.Steps

/-! Traverse the published order backwards. Every usable record
skips the constructor, including the one tested on the fast path.
The prefix below RAM may end exactly at the tracking floor. -/
namespace M0.Runtime.Metadata.Mark.Loop
open MachCSL M0.Early M0.Mapped Allocation Borrow Pools M0.Regions.Normalize
open FrameMeta (metaSP)
open Cursors (afterMetadata)
open Iris

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {c : Cursors} {done : List Kind} {i n : Nat}
    {r : FreeRAM} {s t u : State} {first : Bool}

omit [Board] [BootWindow] [CurCtx] in
theorem Post.compose {more : List Kind} (h : Post b c done i s u)
    (k : Post b c more n u t) : Post b c more n s t :=
  ⟨k.toStateAt,k.gp.trans h.gp,h.preserved.trans k.preserved⟩

private theorem finishPrefix (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (h : StateAt b c [.kernel,.dtb] 1 false s) :
    ∃ t, Path GF cpu cfg b rsw Start.loopPC s Start.exitPC t ∧
      Post b c (finished b) 0 s t := by
  unfold finished
  split
  · next yes =>
      exact visit (rsw := rsw) cpu hc bank p cov ram supply pages ⟨0,by change 0 < 6; decide⟩
        .unknown h rfl (by decide) yes
  next no => exact stop (rsw := rsw) cpu hc bank p h no

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (h : Ready b c s) :
    ∃ t, Path GF cpu cfg b rsw Start.loopPC s Start.exitPC t ∧ Post b c (finished b) 0 s t := by
  obtain ⟨s₅,p₅,h₅⟩ := usable (rsw := rsw) cpu hc bank p ⟨5,by change 5 < 6; decide⟩ h rfl
  obtain ⟨s₄,p₄,h₄⟩ := visit (rsw := rsw) cpu hc bank p cov ram supply pages
    ⟨4,by change 4 < 6; decide⟩ .dtb h₅.toStateAt rfl (by decide) (by intro bad; contradiction)
  obtain ⟨s₃,p₃,h₃⟩ := usable (rsw := rsw) cpu hc bank p
    ⟨3,by change 3 < 6; decide⟩ h₄.toStateAt rfl
  obtain ⟨s₂,p₂,h₂⟩ := visit (rsw := rsw) cpu hc bank p cov ram supply pages
    ⟨2,by change 2 < 6; decide⟩ .kernel h₃.toStateAt rfl (by decide) (by intro bad; contradiction)
  obtain ⟨s₁,p₁,h₁⟩ := usable (rsw := rsw) cpu hc bank p
    ⟨1,by change 1 < 6; decide⟩ h₂.toStateAt rfl
  obtain ⟨t,p₀,h₀⟩ := finishPrefix (rsw := rsw) cpu hc bank p cov ram supply pages h₁.toStateAt
  exact ⟨t,join p₅ (join p₄ (join p₃ (join p₂ (join p₁ p₀)))),
    ((((h₅.compose h₄).compose h₃).compose h₂).compose h₁).compose h₀⟩

end M0.Runtime.Metadata.Mark.Loop
