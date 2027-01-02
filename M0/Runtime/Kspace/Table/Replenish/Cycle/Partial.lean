import M0.Runtime.Kspace.Table.Replenish.Cycle.Full
import M0.Runtime.Kspace.Table.Replenish.Cycle.Prefix
import M0.Runtime.Kspace.Table.Replenish.Boundary
import M0.Runtime.Kspace.Table.Replenish.ISA

/-! Execute every verified batch before stopping at the first
uncovered request. The saved loop state identifies the exact slot,
child count, table bytes and remaining free memory at the call. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer.Pools (View)
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {img : Image} {b : BootConfig} {s : State} {root : PAddr} {d i : Nat}
    {x : BitVec 32} {l : BitVec 8} {n : BitVec 16} {regs : RegMap}
    {inv : Cached.Inventory} {y : View} {history : Refill.History} {f : Bytes}
    {rows : Switch.Code}


variable {k : Nat}

def partialRows (rows : Switch.Code) := (rows ++ Cached.resumeRows) ++ boundaryRows

def Interrupted (img : Image) (b : BootConfig) (regs : RegMap) (t : State) (root : PAddr)
    (d i : Nat) (x : BitVec 32) (l : BitVec 8) (n : BitVec 16)
    (f : Bytes) (inv : Cached.Inventory) (y : View) (k : Nat) (out : Output) :=
  Installed b root i f inv out (i + 8*k) ∧
  out.view = skip y k ∧ ¬ Eligible b d out.view ∧
  ∃ u, Cached.Exhausted img b regs u root d (i + 8*k) x l (n + BitVec.ofNat 16 (8*k))
      out.page out.cache out.view out.history ∧ Boundary img b u t root d out.cache.count out.view

/-- The allocator response keeps the extension cells even when a batch
is interrupted. The failure call changes registers only. -/
theorem Interrupted.isa {t : State} {out : Output}
    (h : Interrupted img b regs t root d i x l n f inv y k out) :
    ∃ word, DirectMap.PTE.Encode.ISA t.mem word b.harts := by
  obtain ⟨_,_,_,_,ex,_,response,last⟩ := h
  have cell := ex.cell.imp fun _ prior => response.isa prior
  split at last
  · rw [last.mem]
    exact cell
  rw [last]
  exact cell

private theorem moreInterrupted {t : State} {out : Output}
    (batch : Cached.Refilled b root inv.pool (selected y) inv.count (after y))
    (later : Interrupted img b regs t root d (i+8) x l (n+8) (Cached.filled f i (selected y))
      (drained inv y) (after y) k out) :
    Interrupted img b regs t root d i x l n f inv y (k+1) out := by
  obtain ⟨placed,view,gap,u,ex,call⟩ := later
  unfold Interrupted
  rw [show i + 8*(k+1) = i + 8 + 8*k by omega,skip,
    show 8*(k+1) = 8 + 8*k by omega,BitVec.ofNat_add,← BitVec.add_assoc]
  exact ⟨Installed.more (Nat.le_add_right ..) batch placed,view,gap,u,ex,call⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {real : BootImage}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem interrupt (elf : Kspace.ImageOK img) (cb : Step (GF := GF) img b cpu cfg rsw real rows)
    (ex : Cached.Exhausted img b regs s root d i x l n f inv y history)
    (deep : 432 ≤ d) (inner : l ≠ 1) (small : n.toNat ≤ i) (hi : i + 8*k < 512)
    (room : Budget y (k+1)) (ok : check b d y k = true) (gap : ¬ Eligible b d (skip y k)) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
      iprop((s.own cpu ∗ block root 4096 f) ∗ Cached.assets real inv)
      (partialRows rows) (boundary (skip y k) d b.harts)
      iprop(∃ t : State, ⌜Interrupted img b regs t root d i x l n f inv y k
          (runFor i f inv y history k)⌝ ∗
        (t.own cpu ∗ block root 4096 (runFor i f inv y history k).page) ∗
          Cached.assets real (runFor i f inv y history k).cache) := by
  induction k generalizing s i n f inv y history with
  | zero =>
    obtain ⟨_,iter,reserve,pages,ro,request⟩ := ex.trace
    have input := prepare p (by omega) iter reserve pages ro request
    obtain ⟨_,_,_,call⟩ := request.trace
    have last := partialCall (rsw := rsw) cpu hc image p cov ram input deep room.room elf.drop call.ret
    let keep := iprop(block root 4096 f ∗ Cached.assets (GF := GF) real inv)
    refine Replay.Program.embedTransition (xs := boundaryRows) ?_ (List.subset_append_right ..)
    rw [skip,runFor]
    apply (last.frame keep).consequence
    · unfold keep
      iintro ⟨⟨Hs,Hroot⟩,Hrest⟩
      iframe Hs Hroot Hrest
    dsimp only [keep]
    iintro ⟨⟨%t,%out,Ht⟩,Hroot,Hrest⟩
    iexists t
    iframe Ht Hroot Hrest
    ipureintro
    refine ⟨⟨[],?_,rfl,rfl,⟨List.Pairwise.nil,by simp⟩⟩,rfl,gap,s,?_,out⟩
    · simp
    simpa using ex
  | succ k ih =>
    have more : i+8 < 512 := by omega
    rw [check_succ,Bool.and_eq_true] at ok
    have valid : Admissible b d y := ⟨room.room,of_decide_eq_true ok.1⟩
    have path := full cpu hc image p cov ram elf.table cb ex deep inner small more valid
    rw [skip,runFor,ite_eq_left more]
    refine Replay.Program.embedTransition (xs := (rows ++ Cached.resumeRows) ++ partialRows rows)
      ?_ (List.append_subset.mpr ⟨List.subset_append_left ..,List.Subset.refl _⟩)
    refine Binary.path.bind (post := fun t =>
        Cached.Exhausted img b regs t root d (i+8) x l (n+8) (Cached.filled f i (selected y))
          (drained inv y) (after y) (history.take (selected y) 3) ∧
        Cached.Refilled b root inv.pool (selected y) inv.count (after y))
      (own := fun t => iprop((t.own cpu ∗ block root 4096 (Cached.filled f i (selected y))) ∗
        Cached.assets real (drained inv y))) path ?_
    rintro t ⟨later,batch⟩
    have tail := ih later (less small more) (by omega) (room.step (shared ex)) ok.2 gap
    apply tail.consequence .rfl
    iintro ⟨%u,%done,H⟩
    iexists u
    iframe H
    ipureintro
    exact moreInterrupted batch done

end M0.Runtime.Kspace.Table.Replenish.Cycle
