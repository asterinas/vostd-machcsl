import LeanRV64D.Option
import LeanRV64D.Arith
import LeanRV64D.Prelude
import LeanRV64D.SdtrigBaseTypes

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

def trigger_privilege_modes_of_bits (vs : (BitVec 1)) (vu : (BitVec 1)) (m : (BitVec 1)) (s : (BitVec 1)) (u : (BitVec 1)) : trigger_privilege_modes :=
  { vs := (bool_bit_backwards vs)
    vu := (bool_bit_backwards vu)
    m := (bool_bit_backwards m)
    s := (bool_bit_backwards s)
    u := (bool_bit_backwards u) }

def is_supported_match_size (address_access_sizes : supported_address_access_sizes) (data_access_sizes : supported_data_access_sizes) (s : (BitVec 3)) (select : Compare_Selection) : SailM Bool := do
  if ((not (trig_match_size_forwards_matches s)) : Bool)
  then (pure false)
  else
    (do
      match select with
      | .Compare_Data =>
        (do
          match (← (trig_match_size_forwards s)) with
          | 0 => (pure true)
          | 8 => (pure data_access_sizes.bits8)
          | 16 => (pure data_access_sizes.bits16)
          | 32 => (pure data_access_sizes.bits32)
          | 48 => (pure data_access_sizes.bits48)
          | 64 => (pure data_access_sizes.bits64)
          | _ => (pure false))
      | .Compare_Address =>
        (do
          match (← (trig_match_size_forwards s)) with
          | 0 => (pure true)
          | 8 => (pure address_access_sizes.bits8)
          | 16 => (pure address_access_sizes.bits16)
          | 32 => (pure address_access_sizes.bits32)
          | 48 => (pure address_access_sizes.bits48)
          | 64 => (pure address_access_sizes.bits64)
          | _ => (pure address_access_sizes.bits128)))

/-- Type quantifiers: k_ex21465027_ : Bool, k_ex21465026_ : Bool, k_ex21465025_ : Bool -/
def legalize_accesses (allowed : Allowed_Accesses) (load : Bool) (store : Bool) (execute : Bool) : (Bool × Bool × Bool) :=
  match allowed with
  | .Allow_Only_R => (load, false, false)
  | .Allow_Only_W => (false, store, false)
  | .Allow_Only_X => (false, false, execute)
  | .Allow_Only_RW => (load, store, false)
  | .Allow_Only_RX => (load, false, execute)
  | .Allow_Only_WX => (false, store, execute)
  | .Allow_Any_One => (load, store, execute)
  | .Allow_Any_Two => (load, store, execute)
  | .Allow_All => (load, store, execute)

/-- Type quantifiers: k_ex21465030_ : Bool, k_ex21465029_ : Bool, k_ex21465028_ : Bool -/
def are_supported_accesses (allowed : Allowed_Accesses) (load : Bool) (store : Bool) (execute : Bool) : Bool :=
  match allowed with
  | .Allow_Only_R => (not (store || execute))
  | .Allow_Only_W => (not (load || execute))
  | .Allow_Only_X => (not (load || store))
  | .Allow_Only_RW => (not execute)
  | .Allow_Only_RX => (not store)
  | .Allow_Only_WX => (not load)
  | .Allow_Any_One => (not ((load && store) || ((load && execute) || (store && execute))))
  | .Allow_Any_Two => (not (load && (store && execute)))
  | .Allow_All => true

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (128 - 1) -/
def idx_is_member (idx : Nat) (idxs : (List Nat)) : Bool :=
  match idxs with
  | [] => false
  | (i :: rest) =>
    (if ((i == idx) : Bool)
    then true
    else (idx_is_member idx rest))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def collect_info (idx : Nat) (cfgs : (List trigger_config)) (info : (BitVec 16)) : SailM (BitVec 16) := do
  let flag := (zero_extend (m := 16) 1#1)
  match cfgs with
  | [] => (pure info)
  | (cfg :: rest) =>
    (do
      let updated_info := info
      let updated_info ← (( do
        match cfg with
        | .icount c =>
          (do
            if ((idx_is_member idx c.tselects) : Bool)
            then
              (do
                (pure (updated_info ||| (flag <<< (BitVec.toNatInt
                        (← (trig_type_bits_backwards TT_icount)))))))
            else (pure updated_info))
        | .itrigger c =>
          (do
            if ((idx_is_member idx c.tselects) : Bool)
            then
              (do
                (pure (updated_info ||| (flag <<< (BitVec.toNatInt
                        (← (trig_type_bits_backwards TT_itrigger)))))))
            else (pure updated_info))
        | .etrigger c =>
          (do
            if ((idx_is_member idx c.tselects) : Bool)
            then
              (do
                (pure (updated_info ||| (flag <<< (BitVec.toNatInt
                        (← (trig_type_bits_backwards TT_etrigger)))))))
            else (pure updated_info))
        | .mcontrol6 c =>
          (do
            if ((idx_is_member idx c.tselects) : Bool)
            then
              (do
                (pure (updated_info ||| (flag <<< (BitVec.toNatInt
                        (← (trig_type_bits_backwards TT_mcontrol6)))))))
            else (pure updated_info)) ) : SailM (BitVec 16) )
      (collect_info idx rest updated_info))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def info_at_index (idx : Nat) (cfgs : (List trigger_config)) : SailM (BitVec 16) := do
  let flag := (zero_extend (m := 16) 1#1)
  let info ← (( do
    (pure (flag <<< (BitVec.toNatInt (← (trig_type_bits_backwards TT_disabled))))) ) : SailM
    (BitVec 16) )
  (collect_info idx cfgs info)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def find_trigger_config_at (t : Trig_Type) (idx : Nat) (cfgs : (List trigger_config)) : (Option trigger_config) :=
  match cfgs with
  | [] => none
  | (cfg :: rest) =>
    (match (t, cfg) with
    | (.TT_none, _) => none
    | (.TT_legacy, _) => none
    | (.TT_mcontrol, _) => none
    | (.TT_tmexttrigger, _) => none
    | (.TT_custom, _) => none
    | (.TT_disabled, _) => none
    | (.TT_reserved, _) => none
    | (.TT_icount, .icount c) =>
      (if ((idx_is_member idx c.tselects) : Bool)
      then (some cfg)
      else (find_trigger_config_at t idx rest))
    | (.TT_itrigger, .itrigger c) =>
      (if ((idx_is_member idx c.tselects) : Bool)
      then (some cfg)
      else (find_trigger_config_at t idx rest))
    | (.TT_etrigger, .etrigger c) =>
      (if ((idx_is_member idx c.tselects) : Bool)
      then (some cfg)
      else (find_trigger_config_at t idx rest))
    | (.TT_mcontrol6, .mcontrol6 c) =>
      (if ((idx_is_member idx c.tselects) : Bool)
      then (some cfg)
      else (find_trigger_config_at t idx rest))
    | _ => (find_trigger_config_at t idx rest))

def get_mcontrol6_config (cfg : trigger_config) : (Option mcontrol6_config) :=
  match cfg with
  | .mcontrol6 c => (some c)
  | _ => none

def get_icount_config (cfg : trigger_config) : (Option icount_config) :=
  match cfg with
  | .icount c => (some c)
  | _ => none

def get_itrigger_config (cfg : trigger_config) : (Option itrigger_config) :=
  match cfg with
  | .itrigger c => (some c)
  | _ => none

def get_etrigger_config (cfg : trigger_config) : (Option etrigger_config) :=
  match cfg with
  | .etrigger c => (some c)
  | _ => none

def trigger_type_of_config (cfg : trigger_config) : Trig_Type :=
  match cfg with
  | .mcontrol6 _ => TT_mcontrol6
  | .icount _ => TT_icount
  | .itrigger _ => TT_itrigger
  | .etrigger _ => TT_etrigger

def tselects_of_config (cfg : trigger_config) : (List Nat) :=
  match cfg with
  | .mcontrol6 c => c.tselects
  | .icount c => c.tselects
  | .itrigger c => c.tselects
  | .etrigger c => c.tselects

def trigger_config_uses_textra (cfg : trigger_config) : Bool :=
  match cfg with
  | .mcontrol6 c => (is_some c.textra_cfg)
  | .icount c => (is_some c.textra_cfg)
  | .itrigger c => (is_some c.textra_cfg)
  | .etrigger c => (is_some c.textra_cfg)

