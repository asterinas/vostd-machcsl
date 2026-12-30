import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Mixed
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Link

/-! With an incomplete 2 MiB slot the nested allocation is delayed
until after the preceding leaves. It consumes the same second cached
frame as the immediate descent for a short suffix. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def takeRows := downRows ++ secondRows

theorem takeIncluded : takeRows ⊆ continuedRows := by
  intro row hit
  apply List.mem_append_left
  rcases List.mem_append.mp hit with normal | alloc
  · rcases List.mem_append.mp normal with start | vacant
    · rcases List.mem_append.mp start with enter | down
      · exact List.mem_append_right _ (List.mem_append_right _ (by
          simp only [rows,inspectRows,List.mem_append,enter,true_or,or_true]))
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ down)))))
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ vacant)))))
  exact List.mem_append_left _ (secondIncluded alloc)

structure Taken (img : Image) (b : BootConfig) (s v : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  gp : v.regs.get 3 = KA.cpuLocal
  trace : ∃ w, Lower img b s w r a word ∧
    Live img b (secondCall img w (newPage b r a)).mem r a word (slots b) ∧
    SecondTrace img b w v r a

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem take (elf : Kspace.Next.ImageOK img) (entry : Reached img b t u r a x word)
    (small : Cursor.wide b.limit = false) (h : Ready img b s r a word (slots b))
    (ne : left b (slots b) ≠ 0) :
    ∃ v : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (stop b)
      iprop(s.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)))
      takeRows AllocEntry.allocReturn
      iprop(v.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b))) ∧
      Taken img b s v r a word := by
  obtain ⟨w,beginPath,deep⟩ := lower (rsw := rsw) cpu hc image p cov ram h ne
  have test := AllocEntry.decision (rsw := rsw) cpu hc image p cov ram deep.indirect (by decide) rfl
  let call := secondCall img w (newPage b r a)
  have before : Live img b call.mem r a word (slots b) :=
    deep.toLive.below p (callRoom.writes w) (by decide +kernel)
  have dispatch := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (AllocEntry.dispatchRun (s := secondTest w (newPage b r a)) before.state.stock.constants elf)
  obtain ⟨child,xs,eq,len,fresh,gap⟩ := entry.secondFresh small
  have pages : Pages b call.mem (xs.reverse ++ [child]) (afterFirst b r a) := by
    have med : 2^21 ≤ b.limit.toNat % 2^30 := by
      have level := deep.page
      unfold tailPage at level
      split at level
      · assumption
      contradiction
    have stock := before.state.stock.pages
    rw [tailPending,tailBalance,ite_eq_left med,ite_eq_left med,eq,List.reverse_cons] at stock
    exact stock
  have space : Walk.StackSpace call.mem := fun ok => (callRoom.writes w).has (deep.space ok)
  obtain ⟨v,path,gp,served⟩ := secondHit (rsw := rsw) (s := call) cpu hc image p
    deep.gp rfl rfl rfl rfl rfl space pages
  exact ⟨v,beginPath.append (((test.append dispatch).append path).frame _),
    gp,w,deep,before,child,xs,eq,len,fresh,gap,served⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
