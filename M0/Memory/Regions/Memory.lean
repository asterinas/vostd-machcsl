import M0.DeviceTree.Arguments.ArgsBoot
import M0.Memory.Reuse
import M0.Memory.Regions.Path

/-! Reserve the deeper stack and parser windows from the same reset RAM.
The last compressed instruction of memcmp shares two fetch bytes with
the first instruction of memcpy. Those bytes are already immutable. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early M0.Regions

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def initPCs := regionPCs ++ initRows.map Prod.fst
def iteratorPCs := initPCs ++ Search.extraRows.map Prod.fst

theorem init_count : initPCs.length = 1678 ∧ initPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

theorem iterator_count : iteratorPCs.length = 2016 ∧ iteratorPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

def searchRows := initRows ++ Search.extraRows
def priorRows := chosenRows ++ additional

def afterStack := afterArgs.takeRange deep 0xc000
def afterSearch := afterStack.takeRows searchRows
def shared := BootImage.window (phys KA.memcpy) 2

def intervals : Slots := [
  (phys KA.parse_memory_regions, 0xb8), (phys KA.memcpyImpl, 0x182),
  (phys KA.memcpy + 2, 6), (phys KA.fdtMemory, 0x48),
  (phys KA.cellSizes, 0x1a8), (phys KA.nodeReg, 0x148), (phys KA.memoryRegions, 0x30)]

theorem shared_old : SharedCode priorRows shared := by
  intro a ha
  refine ⟨phys KA.memcpy - 2, by decide +kernel, by decide +kernel, ?_⟩
  have h := (BootImage.mem_window (a := phys KA.memcpy) (n := 2) (by decide +kernel)).mp ha
  apply (BootImage.mem_window (by decide +kernel)).mpr
  have he : (phys KA.memcpy - 2).toNat + 2 = (phys KA.memcpy).toNat := by decide +kernel
  omega

theorem search_free : ∀ a ∈ unread searchRows shared, afterStack.free a.toNat :=
  afterStack.freshBytes intervals _ _ (by decide +kernel) (by decide +kernel)

structure SearchInput (img : Image) (data : Rust.Fdt.Header) : Prop extends ArgsInput img data where
  stack : img.dataLayout deep 0xc000 true = true
  search : Search.inputOK (roBytes img) (fun i => data (40 + i)) = true
  newCode : codeOK img searchRows = true
  newLayout : img.codeLayout searchRows = true

theorem searchOK (img : Image) (data : Rust.Fdt.Header) (h : SearchInput img data) :
    codeOK img Search.availableRows = true := by
  have hc := h.newCode
  rw [searchRows, codeOK_append, Bool.and_eq_true] at hc
  change codeOK img (((chosenRows ++ additional) ++ initRows) ++ Search.extraRows) = true
  rw [codeOK_append, codeOK_append, codeOK_append, h.code, h.extraCode, hc.1, hc.2]
  rfl

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def deepBytes (img : Image) : Bytes := fun i => img.boot.byte (deep.toNat + i)

def searchRest (img : Image) (data : Rust.Fdt.Header) : IProp GF := iprop%
  block (dtb + BitVec.ofNat 64 M0.bootConfig.dtbBytes) (dtbCapacity - M0.bootConfig.dtbBytes)
    (deviceBytes (boot img data) M0.bootConfig.dtbBytes) ∗ (boot img data).pool afterSearch.free

theorem search_memory (img : Image) (data : Rust.Fdt.Header)
    (hfit : img.fits = true) (h : SearchInput img data) :
    windows img priorRows ∗ argsRest img data ⊢@{IProp GF} |==> (
      windows img Search.availableRows ∗ block deep 0xc000 (deepBytes img) ∗ searchRest img data) := by
  have hl := post_loaded img hfit data
  have hs := img.reserve_block (GF := GF) hl afterArgs deep 0xc000 h.stack
    (by decide +kernel) (by decide +kernel)
  have hp := img.extendCode (GF := GF) hl priorRows searchRows shared h.newLayout shared_old search_free
  rw [show (afterArgs.takeRange deep 0xc000).free = afterStack.free by rfl] at hs
  unfold searchRows at hp
  unfold argsRest searchRest deepBytes
  rw [show afterSearch.free = afterRows afterStack.free (initRows ++ Search.extraRows) by rfl]
  change _ ⊢@{IProp GF} |==> (windows img ((priorRows ++ initRows) ++ Search.extraRows) ∗ _)
  rw [List.append_assoc]
  iintro ⟨#Hprev, Hd, Hpool⟩
  icases hs $$ Hpool with ⟨Hlow, Hpool⟩
  imod hp $$ [Hpool] with ⟨Hw, Hpool⟩
  · iframe Hprev Hpool
  imodintro
  iframe Hd Hlow Hpool
  iapply keep_windows
  iframe Hprev Hw

end Reset
end M0
