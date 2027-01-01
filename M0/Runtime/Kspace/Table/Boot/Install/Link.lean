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

variable {exec : Bool}
variable {b : BootConfig} {s t u v : State} {a pa word : PAddr}
    {i : Nat} {n : BitVec 16} {f : Bytes}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

namespace Insert
variable {l : DirectMap.Page}

theorem prepare {va : PAddr} (h : Ready b s a l pa word i n va exec) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.pteReplace
      (s.own cpu) (Vacant.rows ++ Item.rows) Item.exitPC
      iprop(∃ t : State, ⌜Prepared b s t a l pa i n exec⌝ ∗ t.own cpu) := by
  obtain ⟨v,mark,vacant⟩ := Vacant.run (rsw := rsw) cpu hc image p cov ram h.vacant
  obtain ⟨_,setup,count⟩ := vacant
  have req := h.vacant.request
  have item := Item.run cpu hc image (Tree.access cpu hc b rsw) (Item.fromCount p cursorRoom
    req.frame req.request setup count)
  apply (mark.append item).consequence .rfl
  iintro ⟨%t,%out,Ht⟩
  iexists t
  iframe Ht
  ipureintro
  exact ⟨v,⟨_,setup,count⟩,out⟩

theorem encode {va : PAddr} (h : Ready b s a l pa word i n va exec) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.pteReplace
      (s.own cpu) ((Vacant.rows ++ Item.rows) ++ PageEntry.rows) Item.returnPC
      iprop(∃ t : State, ⌜Encoded b s t a l pa word i n exec⌝ ∗ t.own cpu) := by
  apply (prepare (rsw := rsw) cpu hc image p cov ram h).bind
    (own := fun u : State => u.own cpu)
  intro u prepared
  have current := prepared.isa p h.vacant.request.frame h.isa
  have before := prepared
  obtain ⟨_,_,item⟩ := prepared
  have path := DirectMap.PTE.Encode.run cpu hc image (Tree.access cpu hc b rsw)
    cursorRoom (by decide +kernel) item current.toExtensionBits h.check
  apply path.consequence .rfl
  iintro ⟨%t,%out,Ht⟩
  iexists t
  iframe Ht
  ipureintro
  exact ⟨u,before,out⟩

theorem run {va : PAddr} (h : Ready b s a l pa word i n va exec) (f : Bytes) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.pteReplace
      iprop(s.own cpu ∗ block a 4096 f) rows Write.exitPC
      iprop(∃ t : State, ⌜Post b s t a l pa word i n exec⌝ ∗ t.own cpu ∗ block a 4096 (page f i pa word exec)) := by
  apply (encode (rsw := rsw) cpu hc image p cov ram h).bindFrame (block a 4096 f)
    (own := fun u : State => u.own cpu)
  intro u enc
  have access := Tree.access cpu hc b rsw
  obtain ⟨t,path,out⟩ := Address.run cpu hc image access (enc.destination p h)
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

theorem valid {va : PAddr} (h : Ready b s a l pa word i n va exec) (f : Bytes) :
    (contract (GF := GF) cpu b s a l pa word i n f exec).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  run cpu hc image p cov ram h f

end Insert

theorem run (h : Ready b s a pa word i n f) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.replaceEntry
      iprop(s.own cpu ∗ block a 4096 f) rows Write.exitPC
      iprop(∃ t : State, ⌜Post b s t a pa word i n⌝ ∗ t.own cpu ∗ block a 4096 (page f i pa word)) := by
  obtain ⟨u,read,prior⟩ := DirectMap.Replace.runAt cpu hc image (Tree.access cpu hc b rsw)
    ram h.call h.region f h.index h.bound
  rw [h.empty] at prior
  have body := Insert.run (rsw := rsw) cpu hc image p cov ram (h.insert p prior) f
  rw [show rows = DirectMap.Replace.rows ++ Insert.rows by
    simp only [rows,Insert.rows,leafRows,List.append_assoc]]
  apply (read.append body).consequence .rfl
  iintro ⟨%t,%out,Ht⟩
  iexists t
  iframe Ht
  ipureintro
  obtain ⟨z,⟨w,⟨v,mark,item⟩,encoded⟩,store⟩ := out
  exact ⟨z,⟨w,⟨u,v,prior,mark,item⟩,encoded⟩,store⟩

theorem valid (h : Ready b s a pa word i n f) :
    (contract (GF := GF) cpu b s a pa word i n f).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  run cpu hc image p cov ram h

end M0.Runtime.Kspace.Table.Boot.Install
