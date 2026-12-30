import M0.Runtime.Kspace.Table.Cached.Spec

/-! Lend one initialized child table to a page walker. Removing just
one occurrence retains all other children and the free RAM. The
walker returns the child unchanged, allowing the caller to choose
an unrelated index on the next visit. -/
namespace M0.Runtime.Kspace.Table.Cursor.Pages
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Cached (children assets Inventory)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {a : PAddr} {xs : List PAddr} {inv : Inventory} {real : BootImage}

theorem split (hit : a ∈ xs) :
    children (GF := GF) xs ⊣⊢ block a 4096 (fun _ => 0) ∗ children (xs.erase a) := by
  induction xs with
  | nil => cases hit
  | cons z xs ih =>
    by_cases eq : z = a
    · subst z
      rw [List.erase_cons_head,children]
      exact ⟨.rfl,.rfl⟩
    have view := ih ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))
    rw [List.erase_cons_tail (by simpa using eq)]
    simp only [children]
    constructor
    · iintro ⟨Hz,Hxs⟩
      icases view.1 $$ Hxs with ⟨Ha,Hrest⟩
      iframe Ha Hz Hrest
    iintro ⟨Ha,Hz,Hrest⟩
    iframe Hz
    iapply view.2
    iframe Ha Hrest

def other (real : BootImage) (inv : Inventory) (a : PAddr) : IProp GF :=
  iprop(real.pool inv.pool.free ∗ children (inv.used.erase a))

theorem expose (real : BootImage) (hit : a ∈ inv.used) :
    assets (GF := GF) real inv ⊣⊢ block a 4096 (fun _ => 0) ∗ other real inv a := by
  have view := split (GF := GF) hit
  unfold assets other
  constructor
  · iintro ⟨Hpool,Hxs⟩
    icases view.1 $$ Hxs with ⟨Ha,Hrest⟩
    iframe Ha Hpool Hrest
  iintro ⟨Ha,Hpool,Hrest⟩
  iframe Hpool
  iapply view.2
  iframe Ha Hrest

theorem borrow (real : BootImage) (hit : a ∈ inv.used) :
    assets (GF := GF) real inv ⊢ block a 4096 (fun _ => 0) ∗
      (block a 4096 (fun _ => 0) -∗ assets real inv) := by
  have view := expose (GF := GF) real hit
  apply view.1.trans
  iintro ⟨Ha,Hrest⟩
  iframe Ha
  iintro Hpage
  iapply view.2
  iframe Hpage Hrest

theorem readOnly {K P Q : IProp GF} {cpu : CPU} {cfg : MConf} {pc pf : PAddr}
    {rows : Binary.Code} (hit : a ∈ inv.used)
    (exec : Binary.path phys K cpu cfg pc iprop(P ∗ block a 4096 (fun _ => 0)) rows pf
      iprop(Q ∗ block a 4096 (fun _ => 0))) :
    Binary.path phys K cpu cfg pc iprop(P ∗ assets real inv) rows pf iprop(Q ∗ assets real inv) := by
  have view := expose (GF := GF) real hit
  apply (exec.frame (other real inv a)).consequence
  · iintro ⟨Hp,Hxs⟩
    icases view.1 $$ Hxs with ⟨Ha,Hrest⟩
    iframe Hp Ha Hrest
  iintro ⟨⟨Hq,Ha⟩,Hrest⟩
  iframe Hq
  iapply view.2
  iframe Ha Hrest

end M0.Runtime.Kspace.Table.Cursor.Pages
