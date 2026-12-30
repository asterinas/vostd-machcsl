import M0.Runtime.Kspace.Table.DirectMap.Replace.Preserve
import M0.Runtime.Kspace.Table.DirectMap.Replace.Prologue.Link
import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Link
import M0.Runtime.Kspace.Table.DirectMap.Replace.Pass.Link
import M0.Runtime.Kspace.Table.Cursor.Pages
import M0.Runtime.Kspace.Table.Enter.Lookup

/-! The two ordinary stack-only stages frame the borrowed page
unchanged. The middle stage reads the selected PTE exactly once. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d i : Nat} {a limit va : PAddr} {m : Memory}

open Iris.BI Iris.ProofMode
variable {bank : RamBank} {inv : Cached.Inventory}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access
variable (ram : bank.Within machine.ram)
include ram

theorem runAt (h : Ready s a d limit va) (region : Memset.Region bank a 4096) (f : Bytes)
    (bits : Check.shiftedAt limit va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f) rows exitPC
      iprop(t.own cpu ∗ block a 4096 f) ∧
      Post s t a d limit (Table.Enter.selected f i) va i := by
  obtain ⟨u,beginPath,saved⟩ := Prologue.run cpu hc image access h.opening
  obtain ⟨v,readPath,read⟩ :=
    Read.runAt cpu hc image access ram (h.read saved) region f bits small
  obtain ⟨t,callPath,call⟩ := Pass.run cpu hc image access (h.pass saved read)
  exact ⟨t,((beginPath.frame _).append readPath).append (callPath.frame _),
    post h saved read call⟩

theorem run (h : Ready s a d limit) (region : Memset.Region bank a 4096) (f : Bytes) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f) rows exitPC
      iprop(t.own cpu ∗ block a 4096 f) ∧
      Post s t a d limit (Table.Enter.selected f (Check.idx limit)) :=
  runAt cpu hc image access ram h region f (Check.masked limit) (Read.within limit)

theorem cached (h : Ready s a d limit) (region : Memset.Region bank a 4096)
    (hit : a ∈ inv.used) (real : BootImage) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ Cached.assets real inv) rows exitPC
      iprop(t.own cpu ∗ Cached.assets real inv) ∧ Post s t a d limit 0 := by
  obtain ⟨t,path,out⟩ := run cpu hc image access ram h region (fun _ => 0)
  rw [Table.Enter.selectedZero] at out
  exact ⟨t,Cursor.Pages.readOnly hit path,out⟩

theorem validAt (h : Ready s a d limit va) (region : Memset.Region bank a 4096) (f : Bytes)
    (bits : Check.shiftedAt limit va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    (contract (GF := GF) cpu s a d limit f va i).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := runAt cpu hc image access ram h region f bits small
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem valid (h : Ready s a d limit) (region : Memset.Region bank a 4096) (f : Bytes) :
    (contract (GF := GF) cpu s a d limit f).Valid phys K cpu cfg :=
  validAt cpu hc image access ram h region f (Check.masked limit) (Read.within limit)

end M0.Runtime.Kspace.Table.DirectMap.Replace
