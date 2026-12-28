import M0.Runtime.Format.Serial

/-! Both entry contracts through the first ECALL reached by the
metadata message. The same input supplies the preceding observations. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Mapped Iris Format

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def reachesRequest (img : Image) (start : Checkpoint GF → Prop) : Prop :=
  ∃ ap, let n := ap + Metadata.suffixBlocks i.config
        i.formatAt k img ap start ∧
        start (i.tailPoint k img toWriter (requestGoal n)) ∧
        AtRequest img i.config (i.tailStart k img (i.handoffFile k)) n

theorem request_of_tag {start : Checkpoint GF → Prop} (h : Geometry.Suitable i.config)
    (data : Tables img) (previous : i.reachesTag k img start)
    (resume : ∀ n, i.accepts k img toWriter (requestGoal n) = true →
      start (i.tailPoint k img toWriter (requestGoal n))) :
    i.reachesRequest k img start := by
  obtain ⟨ap,before,_,hit⟩ := previous
  have later := hit.next (i.plan h).image data
  refine ⟨ap,before,resume _ ?_,later⟩
  let n := ap + Metadata.suffixBlocks i.config
  obtain ⟨r,xs,m,_,_,_,run⟩ := later
  unfold accepts
  rw [Replay.Program.executeCached_eq,show (requestGoal n).blocks = n+2 by rfl,run]
  exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,request_observed n r _ _⟩

structure OutputCode (img : Image) : Prop where
  linked : Linked img
  first : ExtraCode img Format.entry.rows
  more : ExtraCode img route.rows
  data : Tables img

omit [CurCtx] in
theorem OutputCode.program {img : Image} (h : OutputCode img) : ProgramCode img toWriter :=
  (h.linked.toProgramCode.insert h.first).insert h.more

variable [Reset.StubWindow] (c : Reloc.Certificate img dt i.config.harts)
    (code : OutputCode img) (fits : img.fits i.config = true) (h : Geometry.Suitable i.config)

include c code fits h in
theorem supervisorRequest (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor) :
    i.reachesRequest (GF := GF) k img (i.supervisorTo k img) := by
  have mapped := Nat.le_trans (Nat.add_le_add_left i.supported.valid.header pa.toNat)
    (i.mappedOfSuitable h)
  apply i.request_of_tag k h code.data
    (i.supervisorTag k c code.linked code.first fits h reserved)
  intro n
  exact i.supervisorRun k img toWriter (requestGoal n) code.program fits reserved mapped
    (i.geometryFits h code.linked.tailLayout fits)

include c code fits h in
theorem bootRequest (a : Reset.Args) (args : i.Stub k a) :
    i.reachesRequest (GF := GF) k img (i.bootTo k a img) := by
  apply i.request_of_tag k h code.data
    (i.bootTag k c code.linked code.first fits h a args)
  intro n
  exact i.bootRun k img toWriter (requestGoal n) a args code.program fits
    (i.geometryFits h code.linked.tailLayout fits)

end M0.Runtime.Input
