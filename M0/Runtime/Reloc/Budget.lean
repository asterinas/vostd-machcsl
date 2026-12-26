import M0.Runtime.Reloc.Certified
import M0.Runtime.Uniform

/-! Derive the outcome of the original bounded replay from file evidence.
For a fixed ELF, DTB and placement the success threshold and coverage
are shared across all enabled boot harts and compatible machines. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc Metadata

set_option maxHeartbeats 440000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) {n : Nat}

omit platform in
private theorem probeOfRun {b : BootConfig} {s t : State}
    (run : program.run b.ram KA.nodeFind s n = some (KA.fmtWrite,t)) (ok : Report b t) :
    ∃ count, probe b s n = some (n,count) := by
  rw [← Coverage.run_eq] at run
  obtain ⟨⟨_,seen⟩,trace,eq⟩ := Option.map_eq_some_iff.mp run
  dsimp only at eq
  subst_vars
  refine ⟨Find.pcs.length + Coverage.count program seen,?_⟩
  unfold probe
  rw [Coverage.search_complete terminal trace (Nat.le_refl _)]
  simp [report_iff.mpr ok]

theorem uniformOfCall (h : Suitable i.config) (mapped : pa.toNat + 40 ≤ 2^39)
    (call : AtCall i.config (i.commonStart img) n) :
    ∃ count, i.uniform img (n+suffixBlocks i.config) =
      some (n+suffixBlocks i.config,count) := by
  obtain ⟨s,first,args⟩ := call
  have p := i.plan h
  have space := (i.spaceCommon img p.capacity).transport (Allocation.runShape first)
  obtain ⟨t,last,report,_,_⟩ := Metadata.complete (s := s) p (i.linearBound p mapped) space args
  exact probeOfRun (Replay.Program.chain first last) report

/-- The executable checker succeeds for every sufficient budget. A
smaller budget fails for every choice of boot hart. This says nothing
about the number of retries an atomic instruction can take in hardware. -/
theorem certifiedBudget (c : Certificate img dt i.config.harts) (h : Suitable i.config)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (top : i.config.ram.limit < 2^32) :
    ∃ n count, i.uniform img n = some (n,count) ∧
      ∀ {other : Board} {fw' : Nat} (j : Input other.hw dt pa fw') (k : Fin j.config.harts)
        (budget : Nat), @checkBoot other dt pa fw' j k img budget =
          if n ≤ budget then some (n,count) else none := by
  obtain ⟨steps,call⟩ := i.certifiedCall c h ok mapped top
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) mapped
  obtain ⟨count,checked⟩ := i.uniformOfCall h bound call
  refine ⟨_,count,checked,?_⟩
  intro other fw' j k budget
  have eq := @uniform_onBoard platform dt pa fw i other fw' j img
    (c.regionCount+(c.probeBlocks+53)+steps+suffixBlocks i.config)
  exact @uniform_exact other dt pa fw' j k img _ _ _ (eq.symm.trans checked) budget

end M0.Runtime.Input
