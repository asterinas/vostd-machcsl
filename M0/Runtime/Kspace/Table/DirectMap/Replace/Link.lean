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

theorem atLevel {n : Nat} {l : Page} {base : PAddr}
    (h : Input s a n l base va) (region : Memset.Region bank a 4096) (f : Bytes)
    (bits : Check.shiftedLevel l va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f) rows exitPC
      iprop(t.own cpu ∗ block a 4096 f) ∧
      Visit s t n l base va (Table.Enter.selected f i) i := by
  obtain ⟨u,beginPath,saved⟩ := Prologue.run cpu hc image access h.opening
  obtain ⟨v,readPath,read⟩ :=
    Read.runAt cpu hc image access ram (h.read saved) region f bits small
  have ready : Pass.Ready v n (base + Check.slotOffset l) (Table.Enter.selected f i)
      (Table.Enter.ord i) :=
    ⟨h.opening.room,read.mem.symm ▸ saved.space,(read.keeps 2 (by decide)).trans saved.stack,
      read.guard,read.pte,read.slot⟩
  obtain ⟨t,callPath,call⟩ := Pass.run cpu hc image access ready
  exact ⟨t,((beginPath.frame _).append readPath).append (callPath.frame _),
    u,v,saved,read,call⟩

theorem validLevel {n : Nat} {l : Page} {base : PAddr}
    (h : Input s a n l base va) (region : Memset.Region bank a 4096) (f : Bytes)
    (bits : Check.shiftedLevel l va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    (contractAt (GF := GF) cpu s a n l base va i f).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := atLevel cpu hc image access ram h region f bits small
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem runAt (h : Ready s a d limit va) (region : Memset.Region bank a 4096) (f : Bytes)
    (bits : Check.shiftedAt limit va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f) rows exitPC
      iprop(t.own cpu ∗ block a 4096 f) ∧
      Post s t a d limit (Table.Enter.selected f i) va i := by
  have input : Input s a (depth d) (.large (first limit)) (Stack.addr d + 48) va :=
    ⟨h.opening,fun saved => h.read saved⟩
  obtain ⟨t,path,⟨u,v,saved,read,call⟩⟩ := atLevel cpu hc image access ram input region f bits small
  change Pass.Post v t (depth d) (Check.guardAt (.large (first limit)) d) _ _ at call
  rw [Check.firstGuard] at call
  exact ⟨t,path,post h saved read call⟩

theorem run (h : Ready s a d limit) (region : Memset.Region bank a 4096) (f : Bytes) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f) rows exitPC
      iprop(t.own cpu ∗ block a 4096 f) ∧
      Post s t a d limit (Table.Enter.selected f (Check.idx limit)) :=
  runAt cpu hc image access ram h region f (Check.masked limit) (Check.idx_lt limit)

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
  validAt cpu hc image access ram h region f (Check.masked limit) (Check.idx_lt limit)

end M0.Runtime.Kspace.Table.DirectMap.Replace
