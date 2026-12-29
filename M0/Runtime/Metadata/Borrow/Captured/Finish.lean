import M0.Runtime.Allocation.Memset.Link
import M0.Runtime.Metadata.Borrow.Captured.Supply

/-! A successful, mapped allocation lends exactly one free page to memset.
The caller recovers its state, the cleared page, and the reduced RAM pool. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode

structure Filled (b : BootConfig) (s t : State) (c : Cursors) (r : FreeRAM) (a : PAddr) : Prop where
  post : Memset.Post s t
  page : Page b a
  «next» : Supply b (c.step 4096).2 (r.takeRange a 4096)

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def finishContract (cpu : CPU) (b : BootConfig) (s : State) (c : Cursors) (r : FreeRAM)
    (a ra : PAddr) (real : BootImage) : Binary.Contract GF where
  entry := Blocks.fillStart
  exitPC := ra
  code := Memset.rows
  pre := iprop(s.own cpu ∗ real.pool r.free)
  post := iprop% ∃ t : State, ⌜Filled b s t c r a⌝ ∗ t.own cpu ∗
    block a 4096 (fun _ => 0) ∗ real.pool (r.takeRange a 4096).free

theorem Supply.finish [BootWindow] {cfg : MConf} {K : IProp GF}
    {s : State} {b : BootConfig} {c : Cursors} {r : FreeRAM} {a ra : PAddr}
    (h : Supply b c r) (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (hit : (c.step 4096).1 = some a) (mapped : a.toNat + 4096 ≤ linearLimit)
    (args : Memset.Args s.regs a ra 4096) (even : jumpPc ra = ra) (real : BootImage) :
    (finishContract (GF := GF) cpu b s c r a ra real).Valid phys K cpu cfg := by
  have page := h.page hit mapped
  have run := Memset.valid cpu hc bank access (.page p page) args even
    (fun j => real.byte (a.toNat + j))
  unfold Binary.Contract.Valid at run ⊢
  dsimp only [finishContract,Memset.contract] at run ⊢
  apply (run.frame (real.pool (r.takeRange a 4096).free)).consequence
  · iintro ⟨Hs,Hpool⟩
    icases h.take bank hit real $$ Hpool with ⟨Ha,Hrest⟩
    iframe Hs Ha Hrest
  iintro ⟨⟨%t,%post,Ht,Ha⟩,Hrest⟩
  iexists t
  iframe Ht Ha Hrest
  ipureintro
  exact ⟨post,page,h.next hit⟩

end M0.Runtime.Metadata.Borrow.Captured
