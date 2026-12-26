import M0.Runtime.Reloc.Certificate
import M0.Runtime.Reloc.IsaExit

/-! File certificates for the whole path from launch to the frame
metadata formatting checkpoint. Neither the CPU extension probe nor
any other interval requires a successful concrete replay. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc Metadata Iris

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    (c : Certificate img dt i.config.harts)

/-- Show the computed masks in the actual global payload. The probe
ends before selecting the allocator and needs no low-bank bound. -/
theorem certifiedProbe (h : Suitable i.config) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) :
    i.ISAProbe img c.regionCount c.probeBlocks ∧
    ∃ v, program.run i.config.ram KA.nodeFind (i.commonStart img)
        (c.regionCount+c.probeBlocks) = some (Allocator.callPC,v) ∧
      Report.Word v.mem IsaExit.payload 8 KernelInit.Isa.low ∧
      Report.Word v.mem (IsaExit.payload+8) 8 KernelInit.Isa.high ∧
      Report.Word v.mem KernelInit.Isa.flagPA 4 2 := by
  obtain ⟨s,t,u,old,pub,init,run,beginning,loop,src⟩ := Feature.ready i c h ok mapped
  obtain ⟨v,last,done⟩ := IsaExit.run (i.plan h) src
  have path := Replay.Program.chain run last
  refine ⟨?_,v,Replay.Program.chain old.reached path,done.low loop.low,
    done.high loop.high,done.flag⟩
  intro s' pre
  have eq : s = s' := (Prod.mk.inj (Option.some.inj (old.reached.symm.trans pre.reached))).2
  subst s'
  exact Feature.reached old init pub (Reserve.top ok) path (Feature.preserved beginning loop done) done

theorem certifiedCall (h : Suitable i.config) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (top : i.config.ram.limit < 2^32) :
    ∃ steps, AtCall i.config (i.commonStart img) (c.regionCount+(c.probeBlocks+53)+steps) := by
  have bridge := i.afterRegionsOfProbe h ok top (i.certifiedProbe c h ok mapped).1
  exact i.callFromRegions h ok mapped c.chosen c.ram c.tables bridge c.cpus

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

include c in
/-- Instantiate the same file evidence at any admissible hart, DTB address
and firmware reservation. The caller supplies no intermediate states. -/
theorem bootCertified (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Suitable i.config) (top : i.config.ram.limit < 2^32) :
    ∃ ap, i.bootTo k a img (i.formatPoint (GF := GF) k img (ap+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (ap+suffixBlocks i.config) count) ∧ i.CopiesFrom k img ap := by
  obtain ⟨_,call⟩ := i.certifiedCall c h (i.geometryFits h linked.tailLayout fits) args.mapped top
  exact ⟨_,i.bootFromCall k a args linked fits h call⟩

include c in
theorem supervisorCertified (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + dt.size ≤ 2^39) (h : Suitable i.config) (top : i.config.ram.limit < 2^32) :
    ∃ ap, i.supervisorTo k img (i.formatPoint (GF := GF) k img (ap+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (ap+suffixBlocks i.config) count) ∧ i.CopiesFrom k img ap := by
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) mapped
  obtain ⟨_,call⟩ := i.certifiedCall c h (i.geometryFits h linked.tailLayout fits) mapped top
  exact ⟨_,i.supervisorFromCall k linked fits reserved bound h call⟩

end M0.Runtime.Input
