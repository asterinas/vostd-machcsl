import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Continue
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ReleaseLink
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ResumeLink

/-! The previous mapping result is a checkpoint. On an incomplete
GiB, execute the destructor and release the nested guards before
constructing the descriptor cursor. The page images are unchanged. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def completeRows := allRows ++ Release.Branch.extra

structure Complete (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ t, Final img b s t r a x word ∧
    if b.limit.toNat % 2^30 = 0 then z = t else Resumed b t z a word (released b r a)

theorem Complete.mapping (h : Complete img b s z r a x word) :
    ∃ t, Final img b s t r a x word := by
  obtain ⟨t,out,_⟩ := h.trace
  exact ⟨t,out⟩

theorem Complete.account (h : Complete img b s z r a x word) : endAt b = b.limit.toNat := by
  obtain ⟨_,out⟩ := h.mapping
  exact out.account

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem finishCursor (small : Cursor.wide b.limit = false) (h : Final img b s t r a x word) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (endPC b)
      iprop(t.own cpu ∗ owned b real r a word) completeRows KA.cursorNew
      iprop(z.own cpu ∗ owned b real r a word) ∧ Complete img b s z r a x word := by
  by_cases zero : b.limit.toNat % 2^30 = 0
  · rw [(h.aligned zero).1]
    have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
      cpu cfg KA.cursorNew iprop(t.own cpu ∗ owned b real r a word)
    exact ⟨t,Replay.Program.embedTransition path (List.nil_subset _),t,h,by rw [ite_eq_left zero]⟩
  rw [(h.complete zero).1]
  obtain ⟨u,dropPath,drop⟩ := dropTail (rsw := rsw) cpu hc image p cov h zero
  obtain ⟨v,dfs,ret⟩ := releaseTail (rsw := rsw) (real := real) cpu hc image p cov ram small zero drop
  obtain ⟨z,exitPath,out⟩ := resume (rsw := rsw) cpu hc image p drop ret
  refine ⟨z,Replay.Program.embedTransition (((dropPath.frame _).append dfs).append
    (exitPath.frame _)) ?_,t,h,by rw [ite_eq_right zero]; exact out⟩
  intro row hit
  simp only [completeRows,allRows,nextRows,emptyRows,releaseRows,cleanupRows,
    Release.Branch.program,List.mem_append] at hit ⊢
  grind only

theorem toDescriptors (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) completeRows KA.cursorNew
      iprop(∃ z : State, ⌜Complete img b s z r a x word⌝ ∗ z.own cpu ∗ owned b real r a word) := by
  have path := advance (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa
  refine Replay.Program.embedTransition (path.bind
    (own := fun t : State => iprop(t.own cpu ∗ owned b real r a word))
    (ys := completeRows) ?_) ?_
  · intro t out
    obtain ⟨z,after,done⟩ := finishCursor (rsw := rsw) (real := real) cpu hc image p cov ram small out
    apply after.consequence .rfl
    iintro H
    iexists z
    iframe H
    ipureintro
    exact done
  intro row hit
  exact (List.mem_append.mp hit).elim (List.mem_append_left _) id


end M0.Runtime.Kspace.Table.Boot.Linear.Fill
