import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Prepare
import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Counter

/-! Lift the invalid-to-present branch into the active descriptor
mapping. The only writes are the return tag and the node's count. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Count
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {a record dst pte va pa : PAddr}
    {n : BitVec 16}

open Iris.BI Iris.ProofMode

def finish (b : BootConfig) (s : State) (a dst pte : PAddr) (n : BitVec 16) :=
  written (prepared s dst pte) (Slot.pa b a 0) n

theorem post (h : Ready b s a record dst pte n) :
    Post b s (finish b s a dst pte n) a dst n := by
  have first := Writes.store s.mem (physical dst) 1 4
  have second := Writes.store (prepared s dst pte).mem (Slot.pa b a 0) 2 (n+1)
  refine ⟨second.keep (same h.dest 4) (h.apart.elim Or.inr Or.inl),
    same ⟨_,h.preparedCount⟩ _,h.vacant,rfl,?_,_,first,second⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hk
  simp only [finish,written,incremented,loaded,prepared,tagged,tested,
    State.set,RegMap.get,RegMap.set,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a record dst pte n) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows exitPC (t.own cpu) ∧ Post b s t a dst n := by
  have access := Tree.access cpu hc b rsw
  have start := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun h)
  have dyn := Slot.field (rsw := rsw) cpu hc p cov ram h.frame (j := 0) (i := 0) (n := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have trans := Slot.translateField (rsw := rsw) cpu hc p cov ram h.frame (j := 0) (i := 0)
    (by decide) (by decide) (.Load .Data) (Or.inr (Or.inl rfl)) rfl
  simp only [BitVec.add_zero] at dyn trans
  have count := update cpu hc image access (s := prepared s dst pte) dyn trans
    h.descriptor h.preparedCount rfl
  exact ⟨_,start.append count,post h⟩

theorem valid (h : Ready b s a record dst pte n) :
    (contract (GF := GF) cpu b s a dst n).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.PTE.Count
