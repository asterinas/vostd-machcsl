import LeanRV64D.Vector

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

-- https://github.com/leanprover/lean4/issues/13858
-- https://github.com/leanprover/lean4/issues/15685
set_option backward.do.legacy true

-- https://github.com/leanprover/lean4/issues/15661
set_option cleanup.letToHave false

open Sail
open Sail.ArchSem

noncomputable section
namespace LeanRV64D

open ArchSem

namespace Functions

open zilx_mode
open zicondop
open xRET_type
open wxfunct6
open wvxfunct6
open wvvfunct6
open wvfunct6
open wrsop
open write_kind
open wmvxfunct6
open wmvvfunct6
open vxsgfunct6
open vxmsfunct6
open vxmfunct6
open vxmcfunct6
open vxfunct6
open vxcmpfunct6
open vvmsfunct6
open vvmfunct6
open vvmcfunct6
open vvfunct6
open vvcmpfunct6
open vstart_class
open vregno
open vregidx
open vmlsop
open vlewidth
open visgfunct6
open virtaddr
open vimsfunct6
open vimfunct6
open vimcfunct6
open vifunct6
open vicmpfunct6
open vfwunary0
open vfunary1
open vfunary0
open vfnunary0
open vextfunct6
open vector_support
open uop
open trigger_config
open trigger_addr_type
open tdata
open stateen_bit
open sopw
open sop
open seed_opst
open rounding_mode
open ropw
open rop
open rmvvfunct6
open rivvfunct6
open rfwvvfunct6
open rfvvfunct6
open regno
open regidx
open read_kind
open pte_check_failure
open pmpAddrMatch
open physaddr
open page_based_mem_type
open option
open nxsfunct6
open nxfunct6
open nvsfunct6
open nvfunct6
open ntl_type
open nisfunct6
open nifunct6
open mvxmafunct6
open mvxfunct6
open mvvmafunct6
open mvvfunct6
open mmfunct6
open misaligned_exception
open mem_payload
open maskfunct3
open mask_type
open loop_chain_state
open landing_pad_expectation
open iop
open instruction
open indexed_mop
open hlvop
open fwvvmafunct6
open fwvvfunct6
open fwvfunct6
open fwvfmafunct6
open fwvffunct6
open fwffunct6
open fvvmfunct6
open fvvmafunct6
open fvvfunct6
open fvfmfunct6
open fvfmafunct6
open fvffunct6
open fregno
open fregidx
open float_class
open f_un_x_op_H
open f_un_x_op_D
open f_un_rm_xf_op_S
open f_un_rm_xf_op_H
open f_un_rm_xf_op_D
open f_un_rm_fx_op_S
open f_un_rm_fx_op_H
open f_un_rm_fx_op_D
open f_un_rm_ff_op_S
open f_un_rm_ff_op_H
open f_un_rm_ff_op_D
open f_un_op_x_S
open f_un_op_f_S
open f_un_f_op_H
open f_un_f_op_D
open f_madd_op_S
open f_madd_op_H
open f_madd_op_D
open f_bin_x_op_H
open f_bin_x_op_D
open f_bin_rm_op_S
open f_bin_rm_op_H
open f_bin_rm_op_D
open f_bin_op_x_S
open f_bin_op_f_S
open f_bin_f_op_H
open f_bin_f_op_D
open extop_zbb
open extension
open exception
open event_csr
open csrop
open cregidx
open checked_cbop
open cfregidx
open cbop_zicbop
open cbop_zicbom
open cbie
open cacheop
open bropw_zbb
open brop_zbs
open brop_zbkb
open brop_zbb
open breakpoint_cause
open bop
open biop_zbs
open biop
open barrier_kind
open amoop
open agtype
open access_kind
open XtvecModeReservedBehavior
open XipReadType
open XenvcfgCbieReservedBehavior
open WaitReason
open VectorHalf
open Trigger
open Trig_Type
open Trig_Match
open Trig_Action
open TrapVectorMode
open TrapCause
open TranslationStage
open Step
open Splittability
open Software_Check_Code
open Signedness
open Sdtrig_breakpoint_reentrancy
open SWCheckCodes
open SATPMode
open Reservability
open Register
open RV32ZdinxOddRegisterReservedBehavior
open Privileged_ISA_Version
open Privilege
open PointerMaskingMode
open PmpWriteOnlyReservedBehavior
open PmpAddrMatchType
open PTW_Error
open PTE_Check
open PM_Ext
open OOBVstartReservedBehavior
open MemoryTriggerPayload
open MemoryRegionType
open MemoryAccessType
open MControl_Variant
open IregType
open InterruptType
open IllegalVtypeReservedBehavior
open IllegalPrivilegeReservedBehavior
open ISA_Format
open Hit
open HartState
open HGATPMode
open FflagsDirtyPolicy
open FetchResult
open FetchBytes_Result
open FeatureEnabledResult
open FcsrRmReservedBehavior
open Ext_DataAddr_Check
open ExtStatus
open ExtContextPolicy
open ExecutionResult
open ExceptionType
open Event
open Compare_Selection
open CSRCheckResult
open CSRBitConfig
open CSRAccessType
open AtomicSupport
open Architecture
open AmocasOddRegisterReservedBehavior
open Allowed_Accesses
open AllowedCBIE

def undefined_mhselect_config (_ : Unit) : SailM mhselect_config := do
  (pure { mcontext_match := ← (do (undefined_bool ()))
          vmid_match := ← (do (undefined_bool ())) })

def undefined_sselect_config (_ : Unit) : SailM sselect_config := do
  (pure { scontext_match := ← (do (undefined_bool ()))
          asid_match := ← (do (undefined_bool ())) })

def undefined_textra_config (_ : Unit) : SailM textra_config := do
  (pure { mhselect := ← (do (undefined_mhselect_config ()))
          sselect := ← (do (undefined_sselect_config ())) })

def undefined_supported_address_access_sizes (_ : Unit) : SailM supported_address_access_sizes := do
  (pure { bits8 := ← (do (undefined_bool ()))
          bits16 := ← (do (undefined_bool ()))
          bits32 := ← (do (undefined_bool ()))
          bits48 := ← (do (undefined_bool ()))
          bits64 := ← (do (undefined_bool ()))
          bits128 := ← (do (undefined_bool ())) })

def undefined_supported_data_access_sizes (_ : Unit) : SailM supported_data_access_sizes := do
  (pure { bits8 := ← (do (undefined_bool ()))
          bits16 := ← (do (undefined_bool ()))
          bits32 := ← (do (undefined_bool ()))
          bits48 := ← (do (undefined_bool ()))
          bits64 := ← (do (undefined_bool ())) })

def undefined_trigger_privilege_modes (_ : Unit) : SailM trigger_privilege_modes := do
  (pure { m := ← (do (undefined_bool ()))
          s := ← (do (undefined_bool ()))
          u := ← (do (undefined_bool ()))
          vs := ← (do (undefined_bool ()))
          vu := ← (do (undefined_bool ())) })

def undefined_Allowed_Accesses (_ : Unit) : SailM Allowed_Accesses := do
  (internal_pick
    [Allow_Only_R, Allow_Only_W, Allow_Only_X, Allow_Only_RW, Allow_Only_RX, Allow_Only_WX, Allow_Any_One, Allow_Any_Two, Allow_All])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 8 -/
def Allowed_Accesses_of_num (arg_ : Nat) : Allowed_Accesses :=
  match arg_ with
  | 0 => Allow_Only_R
  | 1 => Allow_Only_W
  | 2 => Allow_Only_X
  | 3 => Allow_Only_RW
  | 4 => Allow_Only_RX
  | 5 => Allow_Only_WX
  | 6 => Allow_Any_One
  | 7 => Allow_Any_Two
  | _ => Allow_All

def num_of_Allowed_Accesses (arg_ : Allowed_Accesses) : Int :=
  match arg_ with
  | .Allow_Only_R => 0
  | .Allow_Only_W => 1
  | .Allow_Only_X => 2
  | .Allow_Only_RW => 3
  | .Allow_Only_RX => 4
  | .Allow_Only_WX => 5
  | .Allow_Any_One => 6
  | .Allow_Any_Two => 7
  | .Allow_All => 8

def configured_triggers : (List trigger_config) :=
  [(mcontrol6
    { maskmax6 := 63
      address_select_matches_all_addresses := true
      supported_address_access_sizes := 
        { bits8 := true
          bits16 := true
          bits32 := true
          bits48 := true
          bits64 := true
          bits128 := true }
      supported_data_access_sizes := 
        { bits8 := true
          bits16 := true
          bits32 := true
          bits48 := true
          bits64 := true }
      allowed_modes := 
        { m := true
          s := true
          u := true
          vs := true
          vu := true }
      allowed_accesses := Allow_All
      allow_chain := true
      textra_cfg := 
        (some
          { mhselect := 
              { mcontext_match := true
                vmid_match := true }
            sselect := 
              { scontext_match := true
                asid_match := true } })
      tselects := [0, 1, 2, 3, 4, 5, 6, 7] }), (icount
    { count_is_hardwired_one := false
      self_write_sets_pending := true
      allowed_modes := 
        { m := true
          s := true
          u := true
          vs := true
          vu := true }
      textra_cfg := 
        (some
          { mhselect := 
              { mcontext_match := true
                vmid_match := true }
            sselect := 
              { scontext_match := true
                asid_match := true } })
      tselects := [0, 1, 2, 3, 4, 5, 6, 7] }), (itrigger
    { supported_interrupts := 
        (sail_mask 64 0b0000000000000000000000000000000000000000000000000011111011101110#64)
      allowed_modes := 
        { m := true
          s := true
          u := true
          vs := true
          vu := true }
      textra_cfg := 
        (some
          { mhselect := 
              { mcontext_match := true
                vmid_match := true }
            sselect := 
              { scontext_match := true
                asid_match := true } })
      tselects := [0, 1, 2, 3, 4, 5, 6, 7] }), (etrigger
    { supported_exceptions := 
        (sail_mask 64 0b0000000000000000000000000000000000000000111111011011111111111111#64)
      allowed_modes := 
        { m := true
          s := true
          u := true
          vs := true
          vu := true }
      textra_cfg := 
        (some
          { mhselect := 
              { mcontext_match := true
                vmid_match := true }
            sselect := 
              { scontext_match := true
                asid_match := true } })
      tselects := [0, 1, 2, 3, 4, 5, 6, 7] })]

