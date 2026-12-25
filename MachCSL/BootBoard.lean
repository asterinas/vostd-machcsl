import MachCSL.HwConfig
import MachCSL.ArchReset
import MachCSL.BootPeel

namespace MachCSL

variable [platform : Board]

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

/-! ## §1 The board's writes -/

def boardInit (hid : BitVec 64) : SailM Unit := do
  sail_model_init ()
  set_pc_reset_address resetVector
  writeReg .mhartid hid
  writeReg .pma_regions bootPMA

/-- What the board's writes establish (Rocq `board_ok`). -/
def bootBoardOk (hid : BitVec 64) (initial : BootRegs) (f : BootRegs) : Prop :=
  f .misa = 0x8000000000000000#64 ∧
  f .mstatus = 0xA00000000#64 ∧
  f .mseccfg = 0#64 ∧
  f .menvcfg = 0#64 ∧
  f .htif_tohost_base = none ∧
  f .pma_regions = bootPMA ∧
  f .pc_reset_address = resetVector ∧
  f .mhartid = hid ∧
  f .mie = initial .mie ∧
  f .mideleg = initial .mideleg ∧
  f .senvcfg = 0#64 ∧
  f .sstateen0 = 0#32 ∧
  f .henvcfg = 0#64 ∧
  f .hstatus = 0x200000000#64 ∧
  f .written_trigger_index = none ∧
  f .triggers = Vector.replicate 8 (.T_disabled default) ∧
  f .tcontrol = 0#64 ∧
  f .medeleg = initial .medeleg

/-- Rocq `exec_board_init`: the board's writes, from ANY file. -/
theorem bootFin_boardInit (hid : BitVec 64) (f : BootRegs) :
    BootFin (fun _ f' => bootBoardOk hid f f') (boardInit hid) f := by
  unfold boardInit
  boot_peel
  refine bootFin_pure _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals boot_lk
  all_goals first | rfl | decide +kernel | with_unfolding_all rfl

end MachCSL
