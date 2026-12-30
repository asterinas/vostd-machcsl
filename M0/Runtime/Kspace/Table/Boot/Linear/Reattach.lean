import M0.Runtime.Kspace.Table.Boot.Linear.Nested

/-! Install the level-one table in the first slot of the level-two
table and return to CursorMut::map. The original root and GiB page
remain framed, together with the five pages left in the cache. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap
open AllocEntry.Success (Packed)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {t v z w y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {real : BootImage}

def reattachRows := encodeRows ++ (AllocEntry.installRows ++ AllocEntry.leaveRows)

theorem reattachIncluded : reattachRows ⊆ attachRows := by
  intro row hit
  simp only [reattachRows,attachRows,storeRows,claimRows,encodeRows,List.mem_append] at hit ⊢
  rcases hit with pack|(store|leave)
  · exact .inl (.inl (.inr pack))
  · exact .inl (.inr store)
  exact .inr leave

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def nestedRest (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop(block (a+4096) 4096 (extended b r a word) ∗ block a 4096 (result b r a).page ∗
    real.pool ((secondPool b r a).takeRange (nestedPage b r a) 4096).free ∗
    Cached.children ((result b r a).cache.used.erase (a+4096)))

def nestedPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop(block (newPage b r a) 4096 (nestedTable b r a) ∗
    block (nestedPage b r a) 4096 (fun _ => 0) ∗ nestedRest b real r a word)

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem Second.finish (h : Second img b w v r a word)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a))
    (packed : Packed b v y (nestedPage b r a) callDepth 2) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.reprReturn
      iprop(y.own cpu ∗ block (newPage b r a) 4096 (fun _ => 0))
      (AllocEntry.installRows ++ AllocEntry.leaveRows) Vacancy.resumePC
      iprop(∃ j : State, ⌜Reattached img b w j r a word⌝ ∗ j.own cpu ∗
        block (newPage b r a) 4096 (nestedTable b r a)) := by
  obtain ⟨_,_,_,_,diff,served⟩ := h.pick
  obtain ⟨sp,_,_,_,ra,_⟩ := deep.fields
  intro code ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hparent⟩,HΦ⟩
  ihave %pre := h.input (GF := GF) p post deep packed $$ Hm
  obtain ⟨q,store,out⟩ := AllocEntry.Install.runAt (rsw := rsw) cpu hc image p cov ram
    pre.1 (fun _ => 0)
  have done := callbackReturn p sp deep.space served packed h.before.child.frame diff out
  obtain ⟨j,leave,back⟩ := Back.run cpu hc image (Tree.access cpu hc b rsw)
    done.ready ra deep.gp done.tag done.value
  have run := (store.append (leave.frame _)) code ok
  unfold Binary.resumeAt State.own at run
  iapply run
  iframe Hw Hc Hclk Hp HT Hr Hm Hparent
  iintro Hc Hclk Hp HT ⟨⟨Hr,Hm⟩,Hparent⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists j
  unfold nestedTable
  iframe Hr Hm Hparent
  ipureintro
  refine ⟨⟨v,y,q,h,packed,out,done,back⟩,?_,deep.region⟩
  obtain ⟨_,copy,inc⟩ := out.writes
  have frame := h.before.child.frame
  have pos : (Slot.pa b (newPage b r a) 0 + 3).toNat =
      (Slot.pa b (newPage b r a) 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (frame.paAligned p 0 (by decide)) (by decide)
  have low := frame.afterDataAt p 0 (by decide)
  rw [back.mem]
  exact inc.keep (copy.keep pre.2 (.inl (Nat.le_trans (by decide +kernel)
    (Nat.le_trans low (by omega))))) (.inl (by omega))

theorem reattach
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) (out : Second img b w v r a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocReturn
      iprop(v.own cpu ∗ expandedPages b real r a word) reattachRows Vacancy.resumePC
      iprop(∃ j : State, ⌜Reattached img b w j r a word⌝ ∗ j.own cpu ∗ nestedPages b real r a word) := by
  obtain ⟨_,_,_,fresh,_,served⟩ := out.pick
  let g := fun j => real.byte ((nestedPage b r a).toNat + j)
  let rest := iprop(block (newPage b r a) 4096 (fun _ => 0) ∗ nestedRest (GF := GF) b real r a word)
  have take := fresh.take (GF := GF) ram real
  have split : expandedPages (GF := GF) b real r a word ⊢ block (nestedPage b r a) 4096 g ∗ rest := by
    unfold expandedPages pair otherPages rest nestedRest secondPool g
    unfold secondPool at take
    iintro ⟨⟨Hparent,Hchild⟩,Hroot,Hpool,Hused⟩
    icases take $$ Hpool with ⟨Hnew,Hrest⟩
    iframe Hnew Hchild Hparent Hroot Hrest Hused
  have encode := callbackEncode (rsw := rsw) cpu hc image p cov ram served.input fresh.2.1 g split
  refine Binary.path.bind (post := fun y => Packed b v y (nestedPage b r a) callDepth 2)
    (own := fun y => iprop(y.own cpu ∗ block (nestedPage b r a) 4096 (fun _ => 0) ∗ rest))
    (xs := encodeRows) (ys := AllocEntry.installRows ++ AllocEntry.leaveRows) encode ?_
  intro y packed
  have finish := out.finish (rsw := rsw) cpu hc image p cov ram post deep packed
  apply (finish.frame iprop(block (nestedPage b r a) 4096 (fun _ => 0) ∗
    nestedRest b real r a word)).consequence
  · unfold rest
    iintro ⟨Hy,Hnew,Hchild,Hrest⟩
    iframe Hy Hchild Hnew Hrest
  unfold nestedPages
  iintro ⟨⟨%j,%after,Hj,Hchild⟩,Hnew,Hrest⟩
  iexists j
  iframe Hj Hchild Hnew Hrest
  ipureintro
  exact after

end M0.Runtime.Kspace.Table.Boot.Linear
