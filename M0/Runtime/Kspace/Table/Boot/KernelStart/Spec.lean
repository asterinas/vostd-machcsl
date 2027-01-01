import M0.Runtime.Kspace.Table.Boot.KernelStart.Pages

/-! Program points at the boundary between descriptor pages and the kernel image. -/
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


def endpoint (b : BootConfig) : PAddr :=
  if (following b).bytes = 0 then
    if funded b then DescriptorMap.Regions.returnPC else AllocEntry.allocatePC
  else KA.cursorMap

def program := DescriptorMap.Regions.program

theorem included : KernelMap.fullRows ⊆ program := by
  intro site hit
  have known := KernelMap.included hit
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ known)))

theorem requestIncluded : KernelMap.requestRows ⊆ KernelMap.fullRows :=
  (List.subset_append_left ..).trans (List.subset_append_left ..)

structure Checked (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : if (following b).bytes = 0 then
    ∃ t, Ready img b s t r a x word parent ∧
      if funded b then KernelMap.Built img b t z a (kernelPage b r a) word
        (result b r a).page (leftover b r a)
      else KernelMap.AtAllocate b t z a (kernelPage b r a) (result b r a).page
    else DescriptorMap.Regions.Checked img b s z r a x word parent

theorem Checked.more (h : Checked img b s z r a x word parent)
    (more : (following b).bytes ≠ 0) : Chain.Sent z (following b) := by
  have tr := h.trace
  rw [ite_eq_right more] at tr
  exact tr.more more

theorem Checked.constructed (h : Checked img b s z r a x word parent)
    (last : (following b).bytes = 0) (enough : funded b = true) :
    ∃ t, Ready img b s t r a x word parent ∧ KernelMap.Built img b t z a (kernelPage b r a) word
      (result b r a).page (leftover b r a) := by
  have tr := h.trace
  simp only [ite_eq_left last,ite_eq_left enough] at tr
  exact tr

theorem Checked.request (h : Checked img b s z r a x word parent)
    (last : (following b).bytes = 0) (short : funded b = false) :
    ∃ t, Ready img b s t r a x word parent ∧
      (leftover b r a).pending.length < 2 ∧
      KernelMap.AtAllocate b t z a (kernelPage b r a) (result b r a).page := by
  have tr := h.trace
  simp only [ite_eq_left last,short,Bool.false_eq_true,ite_false] at tr
  obtain ⟨t,ready,call⟩ := tr
  exact ⟨t,ready,Nat.lt_of_not_ge (fun h => Bool.false_ne_true (short.symm.trans (ready.credit.mpr h))),call⟩


end M0.Runtime.Kspace.Table.Boot.KernelStart
