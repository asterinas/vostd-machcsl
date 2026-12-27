import M0.DeviceTree.Arguments.ChosenBoot
import M0.Boot.RegionCall

/-! The second device-tree traversal reuses the first traversal's
instruction windows. Only the newly visited bytes need to be allocated. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def argsPCs := chosenPCs ++ Args.extraRows.map Prod.fst

theorem args_count : argsPCs.length = 1601 ∧ argsPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

def regionPCs := argsPCs ++ Regions.rows.map Prod.fst

theorem region_count : regionPCs.length = 1608 ∧ regionPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

def additional := Args.extraRows ++ Regions.rows

def argRegions : Slots := [
  ((KA.highPA KA.infoSlow + 0xd0), 0x78), ((KA.highPA KA.initramfs), 0xde), ((KA.highPA KA.findNode), 0x5c),
  ((KA.highPA KA.property), 0xe0), ((KA.highPA KA.bootargs), 0xd6)]

theorem args_free : ∀ a ∈ Mapped.pcs additional, available remaining.free a 4 :=
  remaining.covered argRegions _ (by decide +kernel) (by decide +kernel)

structure ArgsInput (img : Image) (data : Rust.Fdt.Header) : Prop extends ChosenInput img data where
  args : Args.inputOK (roBytes img) (fun i => data (40 + i)) = true
  extraCode : codeOK img additional = true
  extraLayout : img.codeLayout additional = true

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [CurCtx] in
theorem keep_windows (img : Image) (xs ys : Switch.Code) :
    windows (GF := GF) img xs ∗ windows img ys ⊢ windows img (xs ++ ys) := by
  induction xs with
  | nil =>
    rw [List.nil_append]
    iintro ⟨_, Hy⟩
    iexact Hy
  | cons x xs ih =>
    cases x
    rw [List.cons_append, windows, MachCSL.Binary.windows, MachCSL.Binary.windows]
    iintro ⟨⟨Hx, Hrest⟩, Hy⟩
    iframe Hx
    iapply ih
    iframe Hrest Hy

def afterArgs := remaining.takeRows additional

def argsRest (img : Image) (data : Rust.Fdt.Header) : IProp GF := iprop%
  block (dtb + BitVec.ofNat 64 M0.bootConfig.dtbBytes) (dtbCapacity - M0.bootConfig.dtbBytes)
    (deviceBytes (boot img data) M0.bootConfig.dtbBytes) ∗ (boot img data).pool afterArgs.free

theorem args_memory (img : Image) (data : Rust.Fdt.Header)
    (hfit : img.fits = true) (h : ArgsInput img data) :
    windows img chosenRows ∗ rest img data ⊢@{IProp GF} |==> (
      windows img (chosenRows ++ additional) ∗ argsRest img data) := by
  have hp := img.pool_mapped (GF := GF) (post_loaded img hfit data)
    additional h.extraLayout args_free
  unfold rest argsRest
  rw [show afterArgs.free = afterRows remaining.free additional by rfl]
  iintro ⟨Hprev, Hd, Hpool⟩
  imod hp $$ Hpool with ⟨Hw, Hpool⟩
  imodintro
  iframe Hd Hpool
  iapply keep_windows
  iframe Hprev Hw

end Reset
end M0
