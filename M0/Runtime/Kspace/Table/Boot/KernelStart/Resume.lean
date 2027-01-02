import M0.Runtime.Kspace.Table.Boot.KernelStart.Returned
import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Complete

/-! Compose the two fences and the epilogue. The caller can choose a
translation invariant for the new table that supports the return. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open KernelResume (backPC)

set_option maxHeartbeats 2100000
set_option maxRecDepth 65536

def resumeRows := KernelResume.Fence.rows ++ KernelResume.Return.rows

theorem resumeIncluded : resumeRows ⊆ KernelResume.Activate.reserve :=
  List.append_subset.mpr ⟨KernelResume.Fence.included,KernelResume.Return.included⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM} {x : BitVec 32}
    {a word parent : PAddr} {real : BootImage} {rsw : Nat → BitVec 2}

def resumePages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr)
    (cpu : CPU) (rsw : Nat → BitVec 2) (U : IProp GF) : IProp GF :=
  if prepared b then U else iprop(Tree.token cpu b rsw ∗ outputPages b real r a word parent)

variable [BootWindow] {cfg : MConf}

theorem resumeWith (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (h : Completed img b s u r a x word parent)
    (small : Cursor.wide b.limit = false) (U : IProp GF)
    (pages : prepared b = true → afterFence b real r a word parent cpu rsw ⊢ U)
    (access : prepared b = true →
      KernelResume.Return.Access cpu (finalConfig b a cfg) U KernelExit.callerSP) :
    Binary.transition phys (Tree.token (GF := GF) cpu b rsw)
      (resumePages b real r a word parent cpu rsw U) cpu (finalConfig b a cfg) (finalPC b)
      iprop(u.own cpu ∗ outputPages b real r a word parent) resumeRows (resumePC b)
      iprop(∃ z : State, ⌜Returned img b s z r a x word parent⌝ ∗ z.own cpu) := by
  intro elf ok
  by_cases yes : prepared b = true
  · rw [resumeRows,Binary.codeOK_append,Bool.and_eq_true] at ok
    have first := flush (rsw := rsw) (real := real) cpu hc ram h yes small elf ok.1
    have config : KernelResume.Switch.Configured (GF := GF) (finalConfig b a cfg) (Tree.ppn a) := by
      rw [finalConfig,ite_eq_left yes]
      exact KernelResume.Switch.configured hc _
    have path := KernelResume.Return.valid config image (access yes) (h.returnReady yes)
    simp only [Binary.Contract.Valid,KernelResume.Return.contract] at path
    rw [show jumpPc backPC = backPC by decide +kernel] at path
    have last := path elf ok.2
    rw [resumeRows,resumePC,resumePages,ite_eq_left yes,ite_eq_left yes]
    unfold Binary.resumeAt at first last ⊢
    iintro ⟨Hw,Hc,Hclk,Hp,HT,Hs,HΦ⟩
    icases Binary.windows_append phys elf KernelResume.Fence.rows KernelResume.Return.rows $$ Hw
      with ⟨Hf,Hr⟩
    iapply first
    iframe Hf Hc Hclk Hp HT Hs
    iintro Hc Hclk Hp HT Hu
    ihave HU := pages yes $$ HT
    iapply last
    iframe Hr Hc Hclk Hp HU Hu
    iintro Hc Hclk Hp HU Hz
    iapply HΦ $$ Hc Hclk Hp HU
    iexists KernelResume.Return.restored u KernelExit.callerSP backPC
    iframe Hz
    ipureintro
    exact ⟨u,h,by rw [ite_eq_left yes]⟩
  rw [resumePC,finalPC,resumePages,ite_eq_right yes,ite_eq_right yes,ite_eq_right yes]
  unfold Binary.resumeAt
  iintro ⟨_,Hc,Hclk,Hp,HT,⟨Hu,Hpages⟩,HΦ⟩
  iapply HΦ $$ Hc Hclk Hp [HT Hpages]
  · iframe HT Hpages
  iexists u
  iframe Hu
  ipureintro
  exact ⟨u,h,by rw [ite_eq_right yes]⟩

end M0.Runtime.Kspace.Table.Boot.KernelStart
