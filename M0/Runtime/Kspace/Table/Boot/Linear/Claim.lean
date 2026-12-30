import M0.Runtime.Kspace.Table.Boot.Linear.Hit
import M0.Runtime.Kspace.Table.Cached.Proof

/-! Take the page returned by the cache out of the free pool exactly
once. The same claim, clearing, lock and encoding proofs apply when
the parent pointer refers to an outstanding cursor guard. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open DirectMap
open AllocEntry.Success (Packed)

variable {b : BootConfig} {s t u v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def newPage (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (result b r a).cache.pending.headD 0

theorem AtReturn.pick (h : AtReturn img b s u t r a word) :
    ∃ v xs, Allocating img b s u v a word ∧
      (result b r a).cache.pending = newPage b r a :: xs ∧ xs.length = 6 ∧
      Cached.Fresh b a (result b r a).cache.pool (newPage b r a) ∧
      Served b v t callDepth xs.reverse (newPage b r a) (result b r a).cache.count 3 := by
  obtain ⟨_,_,v,child,xs,call,_,eq,len,fresh,out⟩ := h.trace
  rw [show newPage b r a = child by rw [newPage,eq]; rfl]
  exact ⟨v,xs,call,eq,len,fresh,out⟩

variable {child : PAddr} {xs : List PAddr}

theorem Reached.distinct (h : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false)
    (eq : (result b r a).cache.pending = child :: xs) : child ≠ a+4096 ∧ child ∉ xs.reverse := by
  obtain ⟨_,⟨⟨_,first⟩,_⟩,_⟩ := h.trace
  obtain ⟨_,⟨_,_,_,closed,installed,page⟩,_⟩ := (first.install small).1.edits small
  have hit := List.mem_reverse.mp (page.member 0)
  rw [neighbour installed page] at hit
  have used := (closed.archive.children _ hit).2.2.1
  have disjoint := closed.usable.disjoint
  rw [eq] at used disjoint
  refine ⟨fun same => used (List.mem_cons.mpr (.inl same.symm)),?_⟩
  intro mem
  have bad := (List.pairwise_cons.mp disjoint).1 child (List.mem_reverse.mp mem)
  unfold apart at bad
  omega

structure Encoded (img : Image) (b : BootConfig) (s u z : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ v, AtReturn img b s u v r a word ∧ Packed b v z (newPage b r a) callDepth 3

def claimRows := Cache.Hit.rows ++ (AllocEntry.Success.prefixRows ++ AllocEntry.EncodeChild.rows)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

def otherPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a : PAddr) : IProp GF :=
  iprop(block a 4096 (result b r a).page ∗
    real.pool ((result b r a).cache.pool.takeRange (newPage b r a) 4096).free ∗
    Cached.children ((result b r a).cache.used.erase (a+4096)))

def pair (b : BootConfig) (r : FreeRAM) (a : PAddr) (parent : Bytes) : IProp GF :=
  iprop(block (a+4096) 4096 parent ∗ block (newPage b r a) 4096 (fun _ => 0))

theorem toClaim (h : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (atCache : AtCache img b s u t a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.exitPC
      iprop(t.own cpu ∗ pages b real r a word) claimRows AllocEntry.reprReturn
      iprop(∃ z : State, ⌜Encoded img b s u z r a word⌝ ∗
        (z.own cpu ∗ pair b r a (table word (count b))) ∗ otherPages b real r a) := by
  obtain ⟨v,hit,ret⟩ := toHit cpu hc image (Tree.access cpu hc b rsw) p cov h small atCache
  obtain ⟨_,_,_,_,_,fresh,out⟩ := ret.pick
  let g := fun j => real.byte ((newPage b r a).toNat + j)
  have start := AllocEntry.Success.startFromRequest (rsw := rsw) cpu hc image p cov ram
    out.input fresh.2.1 g
  have take := fresh.take (GF := GF) ram real
  apply (hit.frame _).append
  apply Binary.path.bind (post := fun w => AllocEntry.Success.Fresh b v w (newPage b r a) callDepth 3)
    (own := fun w => iprop((w.own cpu ∗ pair b r a (table word (count b))) ∗ otherPages b real r a))
    (b := AllocEntry.lockReturn) (xs := AllocEntry.Success.prefixRows)
  · apply (start.frame iprop(block (a+4096) 4096 (table word (count b)) ∗
        otherPages b real r a)).consequence
    · unfold pages Cursor.Pages.other otherPages
      iintro ⟨Hv,Hroot,Hparent,Hpool,Hused⟩
      icases take $$ Hpool with ⟨Hnew,Hrest⟩
      iframe Hv Hnew Hparent Hroot Hrest Hused
    unfold pair
    iintro ⟨⟨%w,%held,Hw,Hnew⟩,Hparent,Hother⟩
    iexists w
    iframe Hw Hnew Hparent Hother
    ipureintro
    exact held
  intro w held
  have encode := AllocEntry.Success.pointerFromRequest (rsw := rsw) cpu hc image p cov ram
    out.input fresh.2.1.mapped (by decide +kernel) held
  apply (encode.frame iprop(pair b r a (table word (count b)) ∗ otherPages b real r a)).consequence
  · iintro ⟨⟨Hw,Hpair⟩,Hother⟩
    iframe Hw Hpair Hother
  iintro ⟨⟨%z,%packed,Hz⟩,Hpair,Hother⟩
  iexists z
  iframe Hz Hpair Hother
  ipureintro
  exact ⟨v,ret,packed⟩

end M0.Runtime.Kspace.Table.Boot.Linear
