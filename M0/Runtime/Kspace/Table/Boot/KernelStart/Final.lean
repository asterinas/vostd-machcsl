import M0.Runtime.Kspace.Table.Boot.KernelStart.Write
import M0.Runtime.Kspace.Table.Boot.KernelMap.Install.Unlock

/-! End after the image mapping and release, or at the earlier request that still needs a table. -/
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

def finalPC (b : BootConfig) := if prepared b then KernelMap.nextPC else invokePC b
def finalRows := invokeRows ++ (storeRows ++ KernelMap.unlockRows)

structure Reached (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : if prepared b then
    ∃ t, Filled img b s t r a x word parent ∧ KernelMap.Unlocked b z (leftover b r a)
    else Checked img b s z r a x word parent

theorem Reached.done (h : Reached img b s z r a x word parent) (yes : prepared b = true) :
    KernelMap.Unlocked b z (leftover b r a) ∧
      ∃ v t, Invoked img b s v r a x word parent ∧ Stored img b t a word (leftover b r a) := by
  have tr := h.trace
  rw [ite_eq_left yes] at tr
  obtain ⟨t,done,unlocked⟩ := tr
  have run := done.trace
  rw [ite_eq_left yes] at run
  obtain ⟨v,asked,stored⟩ := run
  exact ⟨unlocked,v,t,asked,stored⟩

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
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (filledPC b)
      (t.own cpu) KernelMap.unlockRows (finalPC b) (z.own cpu) ∧
      Reached img b s z r a x word parent := by
  have tr := h.trace
  by_cases yes : prepared b = true
  · rw [ite_eq_left yes] at tr
    obtain ⟨_,_,stored⟩ := tr
    obtain ⟨_,live,out⟩ := stored.trace
    obtain ⟨z,path,unlocked⟩ := KernelMap.unlock (rsw := rsw) cpu hc image p cov ram live out
    rw [filledPC,ite_eq_left yes,finalPC,ite_eq_left yes]
    exact ⟨z,path,by constructor; rw [ite_eq_left yes]; exact ⟨t,h,unlocked⟩⟩
  rw [ite_eq_right yes] at tr
  have prior := tr.trace
  rw [ite_eq_right yes] at prior
  rw [filledPC,ite_eq_right yes,finalPC,ite_eq_right yes]
  exact ⟨t,Replay.Program.embedTransition (Binary.done cpu cfg _ _) (List.nil_subset _),
    by constructor; rw [ite_eq_right yes]; exact prior⟩

end M0.Runtime.Kspace.Table.Boot.KernelStart
