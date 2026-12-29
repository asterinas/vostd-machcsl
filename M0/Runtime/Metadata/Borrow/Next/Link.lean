import M0.Runtime.Metadata.Borrow.Next.Proof
import MachCSL.Binary.Bind

namespace M0.Runtime.Metadata.Borrow.Next
open MachCSL M0.Early M0.Mapped Pools
open Allocation (Plan Page Fields imageBank metaFrame)
open FrameMeta (metaSP trackedStart)
open Unwind (rootSP)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 900000

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s : State} {b : BootConfig} {c : Cursors} {i root : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (map : Descriptor.covered b)
    (hi : i < Descriptor.pages b) (h : Ready b c s i) (page : Page b root) :
    (contract (GF := GF) cpu b c s i root).Valid phys K cpu cfg := by
  have first := Index.valid cpu hc bank access h.atIndex
  unfold Binary.Contract.Valid at first ⊢
  dsimp only [Index.contract,Segment.contract] at first
  dsimp only [contract,rows]
  refine first.bindFrame (bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) (Encode.encoded root 0)) ?_
  intro t index
  have second := Lookup.valid cpu hc bank access (h.atLookup p map hi index) (Encode.encoded root 0)
  unfold Binary.Contract.Valid at second
  dsimp only [Lookup.contract,Segment.Cell.contract] at second
  rw [hit page] at second
  apply second.consequence .rfl
  iintro ⟨%u,%lookup,Hu,Hp⟩
  iexists u
  iframe Hu Hp
  ipureintro
  exact ⟨lookup.mem.trans index.mem,live h index lookup,lookup.word⟩

end M0.Runtime.Metadata.Borrow.Next
