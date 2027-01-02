import M0.Runtime.Kspace.Table.Boot.KernelStart.Write
import M0.Runtime.Kspace.Table.Boot.KernelExit.Resume

/-! On a funded path, publish the root and enter the activation routine.
Earlier exits retain the request that still needs another page table. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open DescriptorMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

def referencePC (b : BootConfig) := if prepared b then KernelResume.refPC else invokePC b
def closeRows := KernelMap.unlockRows ++ KernelExit.completeRows
def finalRows := invokeRows ++ (storeRows ++ closeRows)

structure Reached (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : if prepared b then
    ∃ t, Filled img b s t r a x word parent ∧
      ∃ y, KernelMap.Unlocked b y (leftover b r a) a ∧ KernelExit.Resumed y z a
    else Checked img b s z r a x word parent

theorem Reached.done (h : Reached img b s z r a x word parent) (yes : prepared b = true) :
    (∃ y, KernelMap.Unlocked b y (leftover b r a) a ∧ KernelExit.Resumed y z a) ∧
      ∃ v t, Invoked img b s v r a x word parent ∧ Stored img b t a word (leftover b r a) := by
  have tr := h.trace
  rw [ite_eq_left yes] at tr
  obtain ⟨t,done,unlocked⟩ := tr
  have run := done.trace
  rw [ite_eq_left yes] at run
  obtain ⟨v,asked,stored⟩ := run
  exact ⟨unlocked,v,t,asked,stored⟩

theorem Reached.published (h : Reached img b s z r a x word parent) (yes : prepared b = true) :
    Word z.mem KernelFields.tablePA 8 (Slot.va a 0) ∧
    Word z.mem (KernelFields.tablePA + 8) 1 2 ∧
    z.regs.get 10 = Slot.va a 0 ∧ z.regs.get 11 = 1 ∧ z.regs.get 12 = Slot.va a 0 + 40 := by
  obtain ⟨_,_,resumed⟩ := (h.done yes).1
  obtain ⟨_,_,post⟩ := resumed.trace
  exact ⟨post.data,post.flag,post.root,post.inc,post.ref⟩

theorem Reached.more (h : Reached img b s z r a x word parent)
    (live : (following b).bytes ≠ 0) : Chain.Sent z (following b) := by
  have tr := h.trace
  rw [ite_eq_right (fun (h : prepared b = true) => live (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1))] at tr
  exact tr.more live

theorem Reached.short (h : Reached img b s z r a x word parent)
    (last : (following b).bytes = 0) (short : funded b = false) :
    (leftover b r a).pending.length < 2 ∧
      ∃ t, KernelMap.AtAllocate b t z a (kernelPage b r a) (result b r a).page := by
  have tr := h.trace
  rw [ite_eq_right (by simp [prepared,short])] at tr
  obtain ⟨t,_,lt,req⟩ := tr.request last short
  exact ⟨lt,t,req⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem finish (h : Filled img b s t r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (filledPC b)
      (t.own cpu) closeRows (referencePC b)
      iprop(∃ z : State, ⌜Reached img b s z r a x word parent⌝ ∗ z.own cpu) := by
  have tr := h.trace
  by_cases yes : prepared b = true
  · rw [ite_eq_left yes] at tr
    obtain ⟨_,_,stored⟩ := tr
    obtain ⟨_,live,out⟩ := stored.trace
    obtain ⟨y,path,unlocked⟩ := KernelMap.unlock (rsw := rsw) cpu hc image p cov ram live out stored.root
    have after := KernelExit.complete cpu hc image (Tree.access cpu hc b rsw) unlocked
    rw [filledPC,ite_eq_left yes,referencePC,ite_eq_left yes]
    apply (path.append after).consequence .rfl
    iintro ⟨%z,%released,Hz⟩
    iexists z
    iframe Hz
    ipureintro
    constructor
    rw [ite_eq_left yes]
    exact ⟨t,h,y,unlocked,released⟩
  rw [ite_eq_right yes] at tr
  have prior := tr.trace
  rw [ite_eq_right yes] at prior
  rw [filledPC,ite_eq_right yes,referencePC,ite_eq_right yes]
  have skip : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (invokePC b)
      (t.own cpu) closeRows (invokePC b) (t.own cpu) :=
    Replay.Program.embedTransition (Binary.done cpu cfg _ _) (List.nil_subset _)
  apply skip.consequence .rfl
  iintro Ht
  iexists t
  iframe Ht
  ipureintro
  constructor
  rw [ite_eq_right yes]
  exact prior

end M0.Runtime.Kspace.Table.Boot.KernelStart
