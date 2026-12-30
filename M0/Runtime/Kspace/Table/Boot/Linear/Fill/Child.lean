import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildInput

/-! Re-read the empty slot of the freshly published table and install
the first 4 KiB leaf after the 2 MiB prefix. Keep the state before and
after Entry::replace for the return to the direct-map iterator. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

def childTable (b : BootConfig) (word : PAddr) :=
  Install.page (fun _ => 0) 0 (pos b (slots b)) word

def childRows := Replace.rows ++ Install.Insert.rows

theorem childIncluded : childRows ⊆ continuedRows := by
  intro row hit
  have old : row ∈ rows := (List.mem_append.mp hit).elim
    (fun h => leafRowsIncluded h) (fun h => insertIncluded h)
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ old))

def childRunRows := resumeRows ++ childRows

theorem childRunIncluded : childRunRows ⊆ continuedRows := by
  intro row hit
  exact (List.mem_append.mp hit).elim (fun h => resumeIncluded h) (fun h => childIncluded h)

structure ChildWritten (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ y v, ResumedChild img b s y r a word ∧ ChildVisit y v b ∧
    Install.Insert.Ready b v (nestedPage b r a) .base (pos b (slots b)) word 0 0 ∧
    Install.Insert.Post b v t (nestedPage b r a) .base (pos b (slots b)) word 0 0

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem storeChild (h : ResumedChild img b s y r a word) (visit : ChildVisit y v b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.pteReplace
      iprop(v.own cpu ∗ block (nestedPage b r a) 4096 (fun _ => 0)) Install.Insert.rows PTE.Write.exitPC
      iprop(∃ t : State, ⌜ChildWritten img b s t r a word⌝ ∗ t.own cpu ∗
        block (nestedPage b r a) 4096 (childTable b word)) := by
  intro code ok
  unfold Binary.resumeAt State.own childTable
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hpage⟩,HΦ⟩
  ihave %pre := h.insert (GF := GF) p visit $$ Hm
  have path := Install.Insert.run (rsw := rsw) cpu hc image p cov ram pre (fun _ => 0) code ok
  unfold Binary.resumeAt State.own at path
  iapply path
  iframe Hw Hc Hclk Hp HT Hr Hm Hpage
  iintro Hc Hclk Hp HT ⟨%t,%out,Ht,Htable⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht Htable
  ipureintro
  exact ⟨y,v,h,visit,pre,out⟩

theorem writeChild (h : ResumedChild img b s y r a word) (more : residue b ≠ 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.replaceEntry
      iprop(y.own cpu ∗ block (nestedPage b r a) 4096 (fun _ => 0)) childRows PTE.Write.exitPC
      iprop(∃ t : State, ⌜ChildWritten img b s t r a word⌝ ∗ t.own cpu ∗
        block (nestedPage b r a) 4096 (childTable b word)) := by
  obtain ⟨input,region⟩ := h.input
  obtain ⟨v,path,visit⟩ := Replace.atLevel cpu hc image (Tree.access cpu hc b rsw) ram input region
    (fun _ => 0) (zeroIndex (Cursor.Range.ofPlan p cov) more) (by decide)
  rw [Table.Enter.selectedZero] at visit
  exact path.append (storeChild cpu hc image p cov ram h visit)

theorem childRun (h : Published img b s z r a word) (more : residue b ≠ 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Vacancy.resumePC
      iprop(z.own cpu ∗ block (nestedPage b r a) 4096 (fun _ => 0)) childRunRows PTE.Write.exitPC
      iprop(∃ t : State, ⌜ChildWritten img b s t r a word⌝ ∗ t.own cpu ∗
        block (nestedPage b r a) 4096 (childTable b word)) := by
  obtain ⟨y,path,out⟩ := resumed (rsw := rsw) cpu hc image p cov ram h more
  exact path.append (writeChild cpu hc image p cov ram out more)

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
