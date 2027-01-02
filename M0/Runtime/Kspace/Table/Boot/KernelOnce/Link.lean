import M0.Runtime.Kspace.Table.Boot.KernelOnce.Path
import M0.Runtime.Kspace.Table.Boot.KernelMap.Install.Unlock

/-! Combine the BSS ownership inherited from the descriptor and
image loops with the caller and the general Once contract. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelOnce
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {d : Nat} {va pa ra value : PAddr}
variable {b : BootConfig} {inv : Cached.Inventory} {a : PAddr}

abbrev Returned (s t : State) := Result s t cursorDepth

theorem readyAt (h : KernelMap.Unlocked b s inv a) : Input s cursorDepth :=
  ⟨by constructor <;> decide +kernel,h.stack,h.space,h.gp,h.tableEmpty,h.tableFlag,h.guardWord⟩

theorem Result.publishedRoot (h : Returned s t) (prev : KernelMap.Unlocked b s inv a) :
    Word t.mem KernelFields.tablePA 8 (Slot.va a 0) := by
  rw [← prev.root]
  exact h.data

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : KernelMap.Unlocked b s inv a) :
    Binary.path phys K cpu cfg KernelMap.nextPC (s.own cpu) rows KA.decGuard
      iprop(∃ t : State, ⌜Returned s t⌝ ∗ t.own cpu) :=
  runAt cpu hc image access (readyAt h)

end M0.Runtime.Kspace.Table.Boot.KernelOnce
