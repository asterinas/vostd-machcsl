import M0.Runtime.Kspace.Table.Clear.Proof

/-! Run the same linked caller in both memory presentations. In the
separated case the original machine memory is unchanged and all 4096
bytes of the allocation are returned under exclusive ownership. -/
namespace M0.Runtime.Kspace.Table.Clear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {a sp : PAddr} {bank : RamBank}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (covered : bank.Within machine.ram)

include hc image access covered

theorem run (ready : Ready bank s a sp) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t a := by
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (call ready.toArgs ready.aligned)
  obtain ⟨t,trace,post⟩ := execute ready
  exact ⟨t,first.append (trace.path cpu hc covered access),post⟩

theorem valid (ready : Ready bank s a sp) :
    (contract (GF := GF) cpu s a).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access covered ready
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem isolated (ready : Prepared bank s a sp) (f : Bytes) :
    (isolatedContract (GF := GF) cpu s a f).Valid phys K cpu cfg := by
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (call ready.toArgs ready.aligned)
  have second := Memset.valid cpu hc covered access ready.region (arguments s a) (by decide +kernel) f
  unfold Binary.Contract.Valid at second ⊢
  dsimp only [isolatedContract,Memset.contract] at second ⊢
  apply ((first.frame (block a 4096 f)).append second).consequence .rfl
  iintro ⟨%t,%out,Ht,Hp⟩
  iexists t
  iframe Ht Hp
  ipureintro
  exact ⟨registers out.preserve,out.mem⟩

/-- Remove a page chosen by the buddy allocator from the free RAM
assertion. Selection can be anywhere in the pool. -/
theorem fromPool (ready : Prepared bank s a sp) {r : FreeRAM}
    (free : available r.free a 4096) (real : BootImage) :
    Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ real.pool r.free) rows exitPC
      (iprop% ∃ t : State, ⌜Isolated s t a⌝ ∗ t.own cpu ∗ block a 4096 (fun _ => 0) ∗
        real.pool (r.takeRange a 4096).free) := by
  let f := fun j => real.byte (a.toNat + j)
  have ram := covered.contains ready.region.inside
  have take : real.pool r.free ⊢@{IProp GF}
      block a 4096 f ∗ real.pool (r.takeRange a 4096).free := by
    refine real.pool_bytes curCtx _ _ _ ram ?_ free (fun _ hp => hp)
    intro j hj
    rw [(BootImage.ram_offset ram j hj).2]
  have path := isolated cpu hc image access covered ready f
  unfold Binary.Contract.Valid at path
  dsimp only [isolatedContract] at path
  apply (path.frame (real.pool (r.takeRange a 4096).free)).consequence
  · iintro ⟨Hs,Hpool⟩
    icases take $$ Hpool with ⟨Ha,Hrest⟩
    iframe Hs Ha Hrest
  iintro ⟨⟨%t,%post,Ht,Ha⟩,Hrest⟩
  iexists t
  iframe Ht Ha Hrest
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.Clear
