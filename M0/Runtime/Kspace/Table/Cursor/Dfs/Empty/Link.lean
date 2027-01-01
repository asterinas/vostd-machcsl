import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Proof
import M0.Runtime.Kspace.Table.Cursor.Pages

/-! Traversal on one borrowed child returns its page unchanged. The
entry and the selected subrange need not be the same on successive calls. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Empty
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Start (Slice)

variable {b : BootConfig} {s t : State} {a : PAddr} {i d : Nat} {r : Slice}


open Iris.BI Iris.ProofMode
variable {u : State} {inv : Cached.Inventory}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {K : IProp GF} {cfg : MConf} {bank : RamBank} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (ram : bank.Within machine.ram)
include hc image access ram

theorem run (h : Start.Ready b s a d r) (out : Start.Post b s u a d r)
    (region : Memset.Region bank a 4096) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(u.own cpu ∗ block a 4096 (fun _ => 0))
      rows (exitPC s) iprop(t.own cpu ∗ block a 4096 (fun _ => 0)) ∧ Post s u t := by
  obtain ⟨v,loop,_,same⟩ := scan cpu hc image access ram (Step.Ready.start h out) region
  obtain ⟨w,tail,done⟩ := finish cpu hc image access h.input (u := v)
    (by rw [same.mem]; exact out.saved) (same.stack.trans out.stack)
    (same.gp.trans out.gp) (same.tp.trans out.tp)
  exact ⟨w,loop.append (tail.frame _),done.toRestored,done.mem.trans same.mem⟩

theorem cached (h : Start.Ready b s a d r) (out : Start.Post b s u a d r)
    (region : Memset.Region bank a 4096) (hit : a ∈ inv.used) (real : BootImage) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(u.own cpu ∗ Cached.assets real inv)
      rows (exitPC s) iprop(t.own cpu ∗ Cached.assets real inv) ∧ Post s u t := by
  obtain ⟨v,path,done⟩ := run cpu hc image access ram h out region
  exact ⟨v,Cursor.Pages.readOnly hit path,done⟩

theorem valid (h : Start.Ready b s a d r) (out : Start.Post b s u a d r)
    (region : Memset.Region bank a 4096) :
    (contract (GF := GF) cpu s u a).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc image access ram h out region
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.Cursor.Dfs.Empty
