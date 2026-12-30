import M0.Runtime.Kspace.Table.Boot.Install.Proof

/-! One machine path for every vacant child slot. The exclusive
page block is threaded through the count and encoding calls before
the store changes exactly the selected PTE. -/
namespace M0.Runtime.Kspace.Table.Boot.Install
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v : State} {a pa word : PAddr}
    {i : Nat} {n : BitVec 16} {f : Bytes}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem prepare (h : Ready b s a pa word i n f) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.replaceEntry
      iprop(s.own cpu ∗ block a 4096 f) leafRows KA.pteFromRepr
      iprop(∃ t : State, ⌜Prepared b s t a pa i n⌝ ∗ t.own cpu ∗ block a 4096 f) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,read,prior⟩ := DirectMap.Replace.runAt cpu hc image access ram
    h.call h.region f h.index h.bound
  rw [h.empty] at prior
  obtain ⟨v,mark,vacant⟩ := Vacant.run (rsw := rsw) cpu hc image p cov ram (h.vacant p prior)
  have counted := vacant
  obtain ⟨_,setup,count⟩ := counted
  have item := Item.run cpu hc image access (Item.fromCount p cursorRoom h.held.frame
    (prior.request cursorRoom h.request) setup count)
  apply (read.append ((mark.append item).frame _)).consequence .rfl
  iintro ⟨⟨%t,%out,Ht⟩,Hpage⟩
  iexists t
  iframe Ht Hpage
  ipureintro
  exact ⟨u,v,prior,vacant,out⟩

theorem encode (h : Ready b s a pa word i n f) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.replaceEntry
      iprop(s.own cpu ∗ block a 4096 f) (leafRows ++ PageEntry.rows) Item.returnPC
      iprop(∃ t : State, ⌜Encoded b s t a pa word i n⌝ ∗ t.own cpu ∗ block a 4096 f) := by
  apply (prepare (rsw := rsw) cpu hc image p cov ram h).bind
    (own := fun u : State => iprop(u.own cpu ∗ block a 4096 f))
  intro u prepared
  have current := prepared.isa p h.held.frame h.isa
  have before := prepared
  obtain ⟨_,_,_,_,item⟩ := prepared
  have path := DirectMap.PTE.Encode.run cpu hc image (Tree.access cpu hc b rsw)
    cursorRoom (by decide +kernel) item current h.check
  apply (path.frame _).consequence .rfl
  iintro ⟨⟨%t,%out,Ht⟩,Hpage⟩
  iexists t
  iframe Ht Hpage
  ipureintro
  exact ⟨u,before,out⟩

theorem run (h : Ready b s a pa word i n f) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.replaceEntry
      iprop(s.own cpu ∗ block a 4096 f) rows Write.exitPC
      iprop(∃ t : State, ⌜Post b s t a pa word i n⌝ ∗ t.own cpu ∗ block a 4096 (page f i pa word)) := by
  apply (encode (rsw := rsw) cpu hc image p cov ram h).bind
    (own := fun u : State => iprop(u.own cpu ∗ block a 4096 f))
  intro u enc
  have access := Tree.access cpu hc b rsw
  obtain ⟨t,path,out⟩ := Address.run cpu hc image access (enc.destination p h.held.frame h.narrow)
  have before := enc
  obtain ⟨_,_,encoded⟩ := enc
  have store := Write.run cpu hc access ram h.region h.bound
    out.address (out.value.trans encoded.out) f
  apply ((path.frame _).append store).consequence .rfl
  unfold page
  iintro ⟨Ht,Hpage⟩
  iexists t
  iframe Ht Hpage
  ipureintro
  exact ⟨u,before,out⟩

theorem valid (h : Ready b s a pa word i n f) :
    (contract (GF := GF) cpu b s a pa word i n f).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  run cpu hc image p cov ram h

end M0.Runtime.Kspace.Table.Boot.Install
