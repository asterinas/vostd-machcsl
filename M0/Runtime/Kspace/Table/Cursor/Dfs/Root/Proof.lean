import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Invoke
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Link
import M0.Runtime.Kspace.Table.Cursor.Dfs.Decode.Link
import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Link

/-! Each visit temporarily focuses on the root and then on the
selected child. The same DFS program is used for each nested call. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Root
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Replenish.Cycle (Output RootPage)
open Start (Slice)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {b : BootConfig} {a z q : PAddr} {pool : FreeRAM} {out : Output}
    {page : RootPage b a pool out} {r : Slice} {d i n : Nat}
    {s t u v w : State} {j k : Fin 256} {m m' : Memory}

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

omit [BootWindow] in
theorem focusRoot {K : IProp GF} (real : BootImage)
    (path : Binary.path phys K cpu cfg Read.entry iprop(s.own cpu ∗ block a 4096 out.page)
      Read.rows Read.validPC iprop(t.own cpu ∗ block a 4096 out.page)) :
    Binary.path phys K cpu cfg Read.entry iprop(s.own cpu ∗ owned real a out)
      Read.rows Read.validPC iprop(t.own cpu ∗ owned real a out) := by
  unfold owned
  apply (path.frame (Cached.assets real out.cache)).consequence
  · iintro ⟨Hs,Hr,Hc⟩
    iframe Hs Hr Hc
  iintro ⟨⟨Ht,Hr⟩,Hc⟩
  iframe Ht Hr Hc

omit [BootWindow] in
theorem focusChild {K : IProp GF} (a : PAddr) (out : Output) (real : BootImage)
    (path : Binary.path phys K cpu cfg Read.entry iprop(s.own cpu ∗ Cached.assets real out.cache)
      Empty.rows Step.entry iprop(t.own cpu ∗ Cached.assets real out.cache)) :
    Binary.path phys K cpu cfg Read.entry iprop(s.own cpu ∗ owned real a out)
      Empty.rows Step.entry iprop(t.own cpu ∗ owned real a out) := by
  unfold owned
  apply (path.frame (block a 4096 out.page)).consequence
  · iintro ⟨Hs,Hr,Hc⟩
    iframe Hs Hr Hc
  iintro ⟨⟨Ht,Hc⟩,Hr⟩
  iframe Ht Hr Hc

include hc image p cov ram

theorem visit (h : Ready s u d r page) (real : BootImage) (lo : r.first ≤ i)
    (pt : Step.Ready t a r i) (live : Live u t d r page i) :
    ∃ f, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Read.entry
      iprop(t.own cpu ∗ owned real a out) visitRows Step.entry iprop(f.own cpu ∗ owned real a out) ∧
      Step.Ready f a r i ∧ Live u f d r page (i+1) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨j,idx⟩ := pick h lo pt.more
  have ptr := pt.read h.region
  rw [idx] at ptr
  obtain ⟨v,load,slotOut⟩ := Read.root cpu hc access ram page j ptr
  obtain ⟨w,decodePath,arg⟩ := Decode.run (rsw := rsw) cpu hc image p cov ram (decode p h live slotOut)
  obtain ⟨x,pre⟩ := invoke p h live pt idx slotOut arg
  obtain ⟨c,descend,call⟩ := Descend.run (rsw := rsw) cpu hc image p cov ram pre
  have first := ((focusRoot (out := out) cpu real load).append
    (decodePath.frame (owned real a out))).append (descend.frame (owned real a out))
  have child := call.next pre h.depth h.start.valid lo pt.more
    (by rw [h.fourth]; decide) h.bound
  obtain ⟨g,enter,push⟩ := Start.run (rsw := rsw) cpu hc image p cov ram child
  have hit : page.child j ∈ out.cache.used := List.mem_reverse.mp (page.member j)
  have area := (page.pages.page _ (page.member j)).1.2.1
  obtain ⟨f,loop,back⟩ := Empty.cached cpu hc image access ram child push area hit real
  have returnPC : Empty.exitPC c = Step.entry := by rw [Empty.exitPC,call.ra]; decide +kernel
  rw [returnPC] at loop
  have recurse := (enter.frame (owned real a out)).append (focusChild cpu a out real loop)
  exact ⟨f,first.append recurse,returned p h lo idx pt live slotOut arg pre call push back⟩

end M0.Runtime.Kspace.Table.Cursor.Dfs.Root
