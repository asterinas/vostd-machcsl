import M0.Runtime.Kspace.Table.Boot.ScanData
import M0.Runtime.Kspace.Table.Cursor.Dfs.Begin
import M0.Runtime.Kspace.Table.Cursor.Dfs.Restored

/-! A single DFS call at the level selected by Cursor::new.
The root trace records all recursive acquisitions, while a call
on one empty child makes no writes after the prologue. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Iris.BI Iris.ProofMode
open Cursor.Dfs

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

def scanDepth := cursorDepth - 240
def scanTable (a limit : PAddr) := Cursor.Find.chosen a limit (a+4096)
def scanPC := Cursor.Lock.returnPC

def Scanned (img : Image) (b : BootConfig) (v : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) : Prop :=
  ∃ t u, ∃ h : Directed img b t r a x,
    Start.Post b t u (scanTable a b.limit) scanDepth (slice b.limit) ∧
    Restored t v scanDepth ∧
    if Cursor.wide b.limit then Cursor.Dfs.Root.Post t u v scanDepth (slice b.limit) h.page else Empty.Post t u v

theorem Directed.ready (h : Directed img b t r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Start.Ready b t (scanTable a b.limit) scanDepth (slice b.limit) ∧
    Empty.exitPC t = scanPC := by
  obtain ⟨_,done,locked⟩ := h
  exact beginCall p (done.approach p cov) locked (by decide +kernel)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

private theorem walk (h : Directed img b t r a x)
    (start : Start.Ready b t (scanTable a b.limit) scanDepth (slice b.limit))
    (post : Start.Post b t u (scanTable a b.limit) scanDepth (slice b.limit)) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Dfs.Root.entry
      iprop(u.own cpu ∗ Cursor.Dfs.Root.owned real a (result b r a)) Cursor.Dfs.Root.rows (Empty.exitPC t)
      iprop(∃ v : State, ⌜Scanned img b v r a x⌝ ∗ v.own cpu ∗ Cursor.Dfs.Root.owned real a (result b r a)) := by
  have saved := post
  by_cases wide : Cursor.wide b.limit = true
  · simp only [scanTable,Cursor.Find.chosen,ite_eq_left wide] at start post
    intro code valid
    unfold Binary.resumeAt State.own
    iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hpage⟩,HΦ⟩
    ihave %ready := h.rootReady (GF := GF) p cov wide start post $$ Hm
    obtain ⟨v,path,out⟩ := Cursor.Dfs.Root.run (rsw := rsw) cpu hc image p cov ram ready real
    have run := path code valid
    unfold Binary.resumeAt State.own at run
    iapply run
    iframe Hw Hc Hclk Hp HT Hr Hm Hpage
    iintro Hc Hclk Hp HT ⟨Ht,Hpage⟩
    iapply HΦ $$ Hc Hclk Hp HT
    iexists v
    iframe Ht Hpage
    ipureintro
    exact ⟨t,u,h,saved,Restored.root p ready out,by rw [ite_eq_left wide]; exact out⟩
  simp only [scanTable,Cursor.Find.chosen,ite_eq_right wide] at start post
  obtain ⟨region,member⟩ := h.small (Bool.eq_false_iff.mpr wide)
  obtain ⟨v,path,out⟩ := Empty.cached cpu hc image (Tree.access cpu hc b rsw) ram
    start post region member real
  have sub : Empty.rows ⊆ Cursor.Dfs.Root.rows := by
    intro y hy
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy))
  refine Binary.path.consequence (A := _) (Replay.Program.embedTransition
    (path.frame (block (GF := GF) a 4096 (result b r a).page)) sub) ?_ ?_
  · unfold Cursor.Dfs.Root.owned
    iintro ⟨Hu,Hpage,Hpool⟩
    iframe Hu Hpool Hpage
  unfold Cursor.Dfs.Root.owned
  iintro ⟨⟨Hv,Hpool⟩,Hpage⟩
  iexists v
  iframe Hv Hpage Hpool
  ipureintro
  exact ⟨t,u,h,saved,Restored.empty start post out,by rw [ite_eq_right wide]; exact out⟩

theorem scan (h : Directed img b t r a x) (yes : enough b = true) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg directPC
      iprop(t.own cpu ∗ remaining b real r a) Cursor.Dfs.Root.rows scanPC
      iprop(∃ v : State, ⌜Scanned img b v r a x⌝ ∗ v.own cpu ∗ remaining b real r a) := by
  obtain ⟨start,ret⟩ := h.ready p cov
  obtain ⟨u,path,post⟩ := Start.run (rsw := rsw) cpu hc image p cov ram start
  have finish := walk (real := real) (rsw := rsw) cpu hc image p cov ram h start post
  rw [ret] at finish
  have sub : Start.rows ++ Cursor.Dfs.Root.rows ⊆ Cursor.Dfs.Root.rows := by
    refine List.append_subset.mpr ⟨?_,List.Subset.refl _⟩
    intro y hy
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hy))
  rw [remaining,ite_eq_left yes]
  exact Replay.Program.embedTransition ((path.frame _).append finish) sub

end M0.Runtime.Kspace.Table.Boot
