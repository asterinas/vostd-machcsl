import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Write
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Back

/-! Check the next slot, install its PTE, restore the iterator and run
the test for another iteration. Slots outside the updated one retain
their contents by the PTE store contract. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def stepRows := (callRows ++ Install.Insert.rows) ++ (moveRows ++ DirectMap.Loop.rows)

theorem included : stepRows ⊆ continuedRows := by
  intro site hit
  rcases List.mem_append.mp hit with head | tail
  · have old : site ∈ rows := (List.mem_append.mp head).elim
      (fun h => callIncluded h) (fun h => insertIncluded h)
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ old))
  exact moveIncluded tail

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov

theorem finish (h : Ready img b s r a word i) (hi : i < slots b)
    (call : Call img b s w y r a word i)
    (out : Install.Insert.Post b y t (tailFrame b r a) (tailPage b) (pos b i) word i
      (BitVec.ofNat 16 i)) :
    ∃ z : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg PTE.Write.exitPC
      (t.own cpu) (moveRows ++ DirectMap.Loop.rows) (pc b (i+1)) (z.own cpu) ∧
      Ready img b z r a word (i+1) ∧ savedBounds z = savedBounds s := by
  have base := Cursor.Range.ofPlan p cov
  have access := Tree.access cpu hc b rsw
  obtain ⟨ne,sel⟩ := more base hi
  obtain ⟨_,ready,sent⟩ := h.sent ne sel
  obtain ⟨_,branch⟩ := call.branch
  obtain ⟨v,exit,cursor,space,stack,kept,gp,edit⟩ :=
    back (src := s) cpu hc image access p call.cursor call.state.frame call.saved
      sent.stack sent.ra branch call.visit out (aligned base (Nat.le_of_lt hi)) (inside base hi)
  have after := (call.state.insert p out).keep p edit (Nat.le_refl _)
  have state : Live img b v.mem r a word (i+1) := by
    refine ⟨?_,?_⟩
    · rw [BitVec.ofNat_add]
      exact after
    rw [succ]
    exact cursor
  have test := loopAfterPage kept space stack ready sent
  rw [←succ,←leftSucc] at test
  obtain ⟨z,path,post⟩ := DirectMap.Loop.run cpu hc image access test (range base hi)
  exact ⟨z,exit.append path,state.again p (gp.trans call.gp) ⟨stack,space⟩ post,
    (Loop.post_saved post).trans (boundsRestored kept)⟩

include ram
theorem step (small : Cursor.wide b.limit = false) (h : Ready img b s r a word i) (hi : i < slots b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (pc b i)
      iprop(s.own cpu ∗ block (tailFrame b r a) 4096 (table b word i)) continuedRows (pc b (i+1))
      iprop(∃ z : State, ⌜Ready img b z r a word (i+1) ∧ savedBounds z = savedBounds s⌝ ∗
        z.own cpu ∗ block (tailFrame b r a) 4096 (table b word (i+1))) := by
  obtain ⟨w,y,path,call⟩ := visit (rsw := rsw) cpu hc image p cov ram h hi
  have store := Install.Insert.run (rsw := rsw) cpu hc image p cov ram (call.insert small hi) (table b word i)
  refine Replay.Program.embedTransition ?_ (fun _ hit => included hit)
  refine (path.append store).bind (own := fun t : State =>
    iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (table b word (i+1)))) ?_
  intro t out
  obtain ⟨z,done,ready⟩ := finish (rsw := rsw) cpu hc image p cov h hi call out
  apply (done.frame _).consequence .rfl
  iintro H
  iexists z
  iframe H
  ipureintro
  exact ready

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
