import M0.Runtime.Kspace.Table.Boot.Install.Leaf.Proof

/-! Load, recheck, encode and publish a leaf. The caller supplies
the prior page bytes and the count rather than a replay of the
sequence that initialized them. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear DirectMap
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

open PadIntegral (Read)

variable {exec : Bool}
variable {b : BootConfig} {s t u v w y z : State} {a word pa va : PAddr}
    {l : DirectMap.Page} {i : Nat} {n : BitVec 16} {f : Bytes}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p ram

theorem locate (h : Ready b s a l va pa word i n exec)
    (empty : Table.Enter.selected f i = 0) :
    ∃ w y, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Check.entry
      iprop(s.own cpu ∗ block a 4096 f) lookupRows KA.pteReplace
      iprop(y.own cpu ∗ block a 4096 f) ∧ Located b s w y a l va pa word i n exec := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨w,read,u,check,call⟩ := inspectVacant cpu hc image access ram h.test h.stack h.arg
    h.guard h.frame h.region h.bits h.bound f empty
  obtain ⟨y,path,seen⟩ := Replace.atLevel cpu hc image access ram
    (locateInput h check call) h.region f h.bits h.bound
  rw [empty] at seen
  exact ⟨w,y,read.append path,located p h check call seen⟩

include cov

theorem run (h : Ready b s a l va pa word i n exec)
    (empty : Table.Enter.selected f i = 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Check.entry
      iprop(s.own cpu ∗ block a 4096 f) rows PTE.Write.exitPC
      iprop(∃ t : State, ⌜Post b s t a l va pa word i n exec⌝ ∗
        t.own cpu ∗ block a 4096 (Install.page f i pa word exec)) := by
  obtain ⟨w,y,path,atSlot⟩ := locate (rsw := rsw) cpu hc image p ram h empty
  have write := Insert.run (rsw := rsw) cpu hc image p cov ram atSlot.input f
  apply (path.append write).consequence .rfl
  iintro ⟨%t,%out,H⟩
  iexists t
  iframe H
  ipureintro
  exact ⟨w,y,atSlot,out⟩

theorem valid (h : Ready b s a l va pa word i n exec) (empty : Table.Enter.selected f i = 0) :
    (contract (GF := GF) cpu b s a l va pa word i n f exec).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  run cpu hc image p cov ram h empty

end M0.Runtime.Kspace.Table.Boot.Install.Leaf
