import M0.Runtime.Format.Progress
import MachCSL.PteClass

/-! The next record of a short descriptor initialization addresses
the first byte beyond the Sv48 bootstrap linear leaf. Its root entry
is still owned by the untouched part of the initial physical image.
This gives an actual PTE at the checkpoint, without predicting a trap
or assuming a particular TLB hit or miss. -/
namespace M0.Runtime.Input
open MachCSL M0.Early M0.Mapped M0.Regions.Normalize Iris Iris.BI
open Metadata.Descriptor

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

def nextRoot := KA.rootPageTable + 0x808

def storeVA (s : State) := s.regs.get 12 + (0xfc8#12).signExtend 64

def storeRoot (s : State) :=
  pteAddr KA.rootPPN (vpnIdx (PagingMode.sv48.vpnOf (storeVA s)) 3)

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {img : Image}

/-- The effective address of the decoded SD selects entry 257,
immediately after the 512 GiB linear superpage in entry 256. -/
theorem blockedAddress {s out : State} {real : BootImage}
    (geo : Geometry.Suitable i.config) (short : ¬covered i.config)
    (post : descriptorPost i.config real s out) :
    storeVA out = 0xffff808000000000 ∧ PagingMode.sv48.canonical (storeVA out) ∧
    vpnIdx (PagingMode.sv48.vpnOf (storeVA out)) 3 = 257 ∧ storeRoot out = nextRoot := by
  obtain ⟨_,boundary,_⟩ := i.descriptorBoundary geo short
  have addr := cellAddr (selectedCursor i.config).tail (descriptorCount i.config) 0
    0xfc8#12 (by decide)
  unfold descriptorPost at post
  unfold storeRoot storeVA
  rw [post.current,addr,boundary]
  unfold PagingMode.canonical
  decide +kernel

omit platform in
private theorem unused : avoids (pcs Format.Console.program.rows) 4 nextRoot 8 = true := by
  decide +kernel

theorem rootAvailable (geo : Geometry.Suitable i.config)
    (code : Parser img) (fits : img.fits i.config = true) :
    available i.descriptorPool.free nextRoot 8 := by
  have free := i.tailPool.sound (i.tailKeeps code fits nextRoot 8 (by decide +kernel)
    (by decide +kernel))
  exact (free.after_rows unused).after_range
    (.inr (Nat.le_trans (by decide +kernel) (Metadata.Descriptor.above (i.plan geo))))

/-- Extract the live root word from the same residual pool carried
by descriptorPoint for either firmware handoff. -/
theorem rootWord [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (geo : Geometry.Suitable i.config) (code : Parser img) (fits : img.fits i.config = true)
    (layout : img.dataLayout nextRoot 8 false = true)
    (zero : img.pte [] nextRoot = 0) (firmware : BootImage) :
    let real := i.initial img firmware
    real.pool i.descriptorPool.free ⊢@{IProp GF}
      bytesPointsTo nextRoot 8 (DFrac.own 1) 0 ∗
      real.pool (i.descriptorPool.takeRange nextRoot 8).free := by
  have ram : inRam nextRoot 8 := BootWindow.ram (by decide +kernel)
  have loaded := i.loaded img firmware fits
  have own := (i.initial img firmware).pool_word (GF := GF)
    (keep := (i.descriptorPool.takeRange nextRoot 8).free) curCtx nextRoot 8
    (img.pte [] nextRoot) ram ((loaded.data layout).read_bytes ram)
    (i.rootAvailable geo code fits) (fun _ h => h)
  rw [zero] at own
  exact own

end M0.Runtime.Input
