import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Link
import M0.Runtime.Kspace.Table.Cursor.Pages
import M0.Runtime.Kspace.Table.Cursor.Find.Page

/-! Specialize the arbitrary-PTE load to the constructed address
space. A kernel entry in the parent names exactly one child. Each
freshly cleared child returns to the loop advance for every slot. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Replenish.Cycle (RootPage Output)

variable {b : BootConfig} {r : FreeRAM} {parent a : PAddr} {out : Output}
    {s : State} {i : Nat} {inv : Cached.Inventory} {real : BootImage}

theorem pointer (page : RootPage b parent r out) (j : Fin 256) :
    Enter.selected out.page (256+j.val) = Encode.encoded (page.child j) 0 ∧
    exitPC (Enter.selected out.page (256+j.val)) = validPC := by
  have hi : 256 + j.val < 512 := by omega
  have set := (page.valid hi).mpr (by omega)
  refine ⟨?_,?_⟩
  · rw [page.entries,Loop.installed (page.lookup j)]
  rw [exitPC,set,Find.nonleaf page j]
  rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {K : IProp GF} {cfg : MConf} {bank : RamBank}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (ram : bank.Within machine.ram)
include hc access ram

theorem root (page : RootPage b parent r out) (j : Fin 256)
    (h : Ready bank s parent (256+j.val)) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block parent 4096 out.page)
      rows validPC iprop(t.own cpu ∗ block parent 4096 out.page) ∧
      Post s t (Encode.encoded (page.child j) 0) := by
  have read := run cpu hc access ram h out.page
  rw [(pointer page j).2,(pointer page j).1] at read
  exact read

theorem child (h : Ready bank s a i) (hit : a ∈ inv.used) (real : BootImage) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ Cached.assets real inv)
      rows skipPC iprop(t.own cpu ∗ Cached.assets real inv) ∧ Post s t 0 := by
  obtain ⟨t,exec,post⟩ := empty cpu hc access ram h
  exact ⟨t,Cursor.Pages.readOnly hit exec,post⟩

end M0.Runtime.Kspace.Table.Cursor.Dfs.Read
