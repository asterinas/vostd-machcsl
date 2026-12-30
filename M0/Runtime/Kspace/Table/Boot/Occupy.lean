import M0.Runtime.Kspace.Table.Boot.Replace
import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Link

/-! Count the first direct-map leaf before its PTE is encoded.
The descriptor count has advanced while the page is still empty. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

def Counted (img : Image) (b : BootConfig) (t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) :=
  ∃ s, Replacing img b s r a x ∧ Vacant.Post b s t (a+4096) cursorDepth b.limit 0 0

theorem Counted.fields (h : Counted img b t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    Report.Word t.mem (physical (Setup.parent cursorDepth + 8)) 1 4 ∧
    DirectMap.Replace.Pass.Record t.mem (DirectMap.Replace.depth cursorDepth)
      (DirectMap.Check.guardVA b.limit cursorDepth) 0 (Enter.ord 0) := by
  obtain ⟨_,prior,post⟩ := h
  have lock := (prior.arguments p cov small).1
  have header := (prior.headers p cov small).1
  obtain ⟨_,seen,_⟩ := prior
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  have diff : a ≠ a+4096 := by
    intro eq
    exact (by decide : (4096 : PAddr) ≠ 0) (BitVec.add_right_eq_self.mp eq.symm)
  exact ⟨post.held p cursorRoom lock,
    post.sibling p cursorRoom lock.frame closed.frame diff header,post.count,post.absent,
    by simpa only [DirectMap.Check.idx,small,Bool.false_eq_true,↓reduceIte] using
      post.record p cursorRoom lock.frame⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem occupy (h : Replacing img b s r a x) (small : Cursor.wide b.limit = false) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.pteReplace
      iprop(s.own cpu ∗ remaining b real r a) Vacant.rows Count.exitPC
      iprop(∃ t : State, ⌜Vacant.Post b s t (a+4096) cursorDepth b.limit 0 0⌝ ∗
        t.own cpu ∗ remaining b real r a) := by
  obtain ⟨guard,request,_⟩ := h.arguments p cov small
  have header := (h.headers p cov small).2
  have ready : Setup.Ready b s (a+4096) cursorDepth b.limit := by
    obtain ⟨_,_,prev⟩ := h
    exact Setup.fromReplace cursorRoom (by decide +kernel) prev request guard
  intro code ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hpage⟩,HΦ⟩
  ihave %init := Lock.half (GF := GF) header $$ Hm
  have arg : Vacant.Ready b s (a+4096) cursorDepth b.limit 0 0 := ⟨ready,rfl,init⟩
  obtain ⟨t,path,done⟩ := Vacant.run (rsw := rsw) cpu hc image p cov ram arg
  have run := path code ok
  unfold Binary.resumeAt State.own Setup.entry at run
  iapply run
  iframe Hw Hc Hclk Hp HT Hr Hm
  iintro Hc Hclk Hp HT Ht
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht Hpage
  ipureintro
  exact done

end M0.Runtime.Kspace.Table.Boot
