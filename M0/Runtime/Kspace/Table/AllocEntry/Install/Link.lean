import M0.Runtime.Kspace.Table.AllocEntry.Install.Count
import M0.Runtime.Kspace.Table.AllocEntry.Install.Prepare

/-! Publish the new pointer after FENCE RW,W, then increment the
descriptor's child count. The parent remains a separate resource and
the proof neither reads nor overwrites any of its other entries. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Install
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s : State} {root pte argPtr refPtr : PAddr} {d i : Nat} {n : BitVec 16}

def result (b : BootConfig) (s : State) (root pte argPtr : PAddr) (i : Nat) (n : BitVec 16) :=
  written (reloaded s root pte argPtr i) (Slot.pa b root 0) n

theorem countAt (p : Plan b) (h : InputAt b s root argPtr refPtr i pte n) :
    Word (reloaded s root pte argPtr i).mem (Slot.pa b root 0) 2 n := by
  apply (Writes.store s.mem (physical (argPtr+8)) 8 pte).keep h.count
  exact (apartCount p h.valid h.copyLegal).elim Or.inr Or.inl

theorem post (p : Plan b) (h : InputAt b s root argPtr refPtr i pte n) :
    PostAt b s (result b s root pte argPtr i n) root argPtr refPtr pte n := by
  have hold := Writes.store s.mem (physical (argPtr+8)) 8 pte
  have last := Writes.store (prepared s root pte argPtr i).mem (Slot.pa b root 0) 2 (n+1)
  refine ⟨last.keep (same h.copySpace pte) (apartCount p h.valid h.copyLegal),
    same ⟨_,countAt p h⟩ _,⟨h.frame.1,last.keep (retained h).2 (apartCount p h.valid h.frame.1)⟩,
    ?_,_,hold,last⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c⟩ := hk
  simp only [result,written,lifted,read,reloaded,prepared,State.set,
    RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc image p cov ram

theorem runAt (h : InputAt b s root argPtr refPtr i pte n) (f : Bytes) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg reprReturn
      iprop(s.own cpu ∗ block root 4096 f) installRows leavePC
      iprop(t.own cpu ∗ block root 4096 (updated f i pte)) ∧
      PostAt b s t root argPtr refPtr pte n := by
  have access := Tree.access cpu hc b rsw
  have head := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun h)
  have write := Enter.storePath (s := prepared s root pte argPtr i) cpu hc access ram h.region h.bound
    rfl h.value f
  have load := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (againRun h)
  have take := counter cpu hc access image (Slot.dynamic cpu hc p cov ram h.valid 0 (by decide))
    (s := reloaded s root pte argPtr i) rfl (countAt p h)
  refine ⟨_,?_,post p h⟩
  have path := ((head.frame (block root 4096 f)).append write).append
    ((load.append take).frame (block root 4096 (updated f i pte)))
  simp only [installRows,countRows,List.append_assoc] at path ⊢
  exact path

theorem validAt (h : InputAt b s root argPtr refPtr i pte n) (f : Bytes) :
    (contractAt (GF := GF) cpu b s root argPtr refPtr i pte n f).Valid
      phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := runAt (rsw := rsw) cpu hc image p cov ram h f
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem run (h : Input b s root d i pte n) (f : Bytes) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg reprReturn
      iprop(s.own cpu ∗ block root 4096 f) installRows leavePC
      iprop(t.own cpu ∗ block root 4096 (updated f i pte)) ∧ Post b s t root d pte n := by
  obtain ⟨t,path,out⟩ := runAt (rsw := rsw) cpu hc image p cov ram h.atEntry f
  unfold PostAt at out
  rw [BitVec.add_assoc] at out
  exact ⟨t,path,out⟩

theorem valid (h : Input b s root d i pte n) (f : Bytes) :
    (contract (GF := GF) cpu b s root d i pte n f).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  validAt cpu hc image p cov ram h.atEntry f

end M0.Runtime.Kspace.Table.AllocEntry.Install
