import LeanRV64D.Arith
import LeanRV64D.Prelude
import LeanRV64D.PlatformConfig
import LeanRV64D.SdtrigBaseTypes
import LeanRV64D.SdtrigConfigTypes
import LeanRV64D.SdtrigConfigUtils
import LeanRV64D.SdtrigPriority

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

def undefined_Trigger_Extra_RV32 (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_Trigger_Extra_RV32 (v : (BitVec 32)) : (BitVec 32) :=
  v

def _get_Trigger_Extra_RV32_mhselect (v : (BitVec 32)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 25 23)

def _update_Trigger_Extra_RV32_mhselect (v : (BitVec 32)) (x : (BitVec 3)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 25 23 x)

def _update_Trigger_Extra_RV64_mhselect (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 50 48 x)

def _set_Trigger_Extra_RV32_mhselect (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV32_mhselect r v)

def _get_Trigger_Extra_RV64_mhselect (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 50 48)

def _set_Trigger_Extra_RV64_mhselect (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV64_mhselect r v)

def _get_Trigger_Extra_RV32_mhvalue (v : (BitVec 32)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 31 26)

def _update_Trigger_Extra_RV32_mhvalue (v : (BitVec 32)) (x : (BitVec 6)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 26 x)

def _update_Trigger_Extra_RV64_mhvalue (v : (BitVec 64)) (x : (BitVec 13)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 51 x)

def _set_Trigger_Extra_RV32_mhvalue (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 6)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV32_mhvalue r v)

def _get_Trigger_Extra_RV64_mhvalue (v : (BitVec 64)) : (BitVec 13) :=
  (Sail.BitVec.extractLsb v 63 51)

def _set_Trigger_Extra_RV64_mhvalue (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 13)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV64_mhvalue r v)

def _get_Trigger_Extra_RV32_sbytemask (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 19 18)

def _update_Trigger_Extra_RV32_sbytemask (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 19 18 x)

def _update_Trigger_Extra_RV64_sbytemask (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 36 x)

def _set_Trigger_Extra_RV32_sbytemask (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV32_sbytemask r v)

def _get_Trigger_Extra_RV64_sbytemask (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 39 36)

def _set_Trigger_Extra_RV64_sbytemask (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV64_sbytemask r v)

def _get_Trigger_Extra_RV32_sselect (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)

def _update_Trigger_Extra_RV32_sselect (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 0 x)

def _update_Trigger_Extra_RV64_sselect (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 0 x)

def _set_Trigger_Extra_RV32_sselect (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV32_sselect r v)

def _get_Trigger_Extra_RV64_sselect (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)

def _set_Trigger_Extra_RV64_sselect (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV64_sselect r v)

def _get_Trigger_Extra_RV32_svalue (v : (BitVec 32)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 17 2)

def _update_Trigger_Extra_RV32_svalue (v : (BitVec 32)) (x : (BitVec 16)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 17 2 x)

def _update_Trigger_Extra_RV64_svalue (v : (BitVec 64)) (x : (BitVec 32)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 33 2 x)

def _set_Trigger_Extra_RV32_svalue (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV32_svalue r v)

def _get_Trigger_Extra_RV64_svalue (v : (BitVec 64)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 33 2)

def _set_Trigger_Extra_RV64_svalue (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Trigger_Extra_RV64_svalue r v)

def undefined_Trigger_Extra_RV64 (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_Trigger_Extra_RV64 (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_TExtra (_ : Unit) : SailM TExtra := do
  (pure { mhvalue := ← (do (undefined_bitvector 13))
          mhselect := ← (do (undefined_bitvector 3))
          sbytemask := ← (do (undefined_bitvector 4))
          svalue := ← (do (undefined_bitvector 32))
          sselect := ← (do (undefined_bitvector 2)) })

def sdtrig_mhvalue_len : Nat := 13

def sdtrig_svalue_len : Nat := 32

def mhvalue_mask : (BitVec 13) := (zero_extend (m := 13) (ones (n := sdtrig_mhvalue_len)))

def svalue_mask : (BitVec 32) := (zero_extend (m := 32) (ones (n := sdtrig_svalue_len)))

def TExtra_to_bits (t : TExtra) : (BitVec 64) :=
  (_update_Trigger_Extra_RV64_sselect
    (_update_Trigger_Extra_RV64_svalue
      (_update_Trigger_Extra_RV64_sbytemask
        (_update_Trigger_Extra_RV64_mhselect
          (_update_Trigger_Extra_RV64_mhvalue (Mk_Trigger_Extra_RV64 (zeros (n := 64))) t.mhvalue)
          t.mhselect) t.sbytemask) t.svalue) t.sselect)

def legalize_mhselect (cfg : mhselect_config) (mhselect : (BitVec 3)) : (BitVec 3) :=
  match (mhselect : BitVec 3) with
  | 0b000 => mhselect
  | 0b001 =>
    (if (((hartSupports Ext_H) && cfg.mcontext_match) : Bool)
    then mhselect
    else 0b000#3)
  | 0b010 =>
    (if (cfg.vmid_match : Bool)
    then mhselect
    else 0b000#3)
  | 0b011 => 0b000#3
  | 0b100 =>
    (if (cfg.mcontext_match : Bool)
    then mhselect
    else 0b000#3)
  | 0b101 =>
    (if (((hartSupports Ext_H) && cfg.mcontext_match) : Bool)
    then mhselect
    else 0b000#3)
  | 0b110 =>
    (if (cfg.vmid_match : Bool)
    then mhselect
    else 0b000#3)
  | _ => 0b000#3

def legalize_sselect (cfg : sselect_config) (sselect : (BitVec 2)) : (BitVec 2) :=
  match (sselect : BitVec 2) with
  | 0b00 => sselect
  | 0b01 =>
    (if (cfg.scontext_match : Bool)
    then sselect
    else 0b00#2)
  | 0b10 =>
    (if (cfg.asid_match : Bool)
    then sselect
    else 0b00#2)
  | _ => 0b00#2

def make_trigger_textra (cfg : textra_config) (v : (BitVec 64)) : TExtra :=
  let data := (Mk_Trigger_Extra_RV64 v)
  { mhvalue := ((_get_Trigger_Extra_RV64_mhvalue data) &&& mhvalue_mask)
    mhselect := (legalize_mhselect cfg.mhselect (_get_Trigger_Extra_RV64_mhselect data))
    sbytemask := 
      if (cfg.sselect.scontext_match : Bool)
      then (_get_Trigger_Extra_RV64_sbytemask data)
      else (zeros (n := 4))
    svalue := 
      if ((hartSupports Ext_S) : Bool)
      then ((_get_Trigger_Extra_RV64_svalue data) &&& svalue_mask)
      else (zeros (n := 32))
    sselect := (legalize_sselect cfg.sselect (_get_Trigger_Extra_RV64_sselect data)) }

def disabled_textra_config : textra_config :=
  { mhselect := 
      { mcontext_match := true
        vmid_match := true }
    sselect := 
      { scontext_match := true
        asid_match := true } }

def undefined_trigger_addr_type (_ : Unit) : SailM trigger_addr_type := do
  (internal_pick [TriggerAddress_Load, TriggerAddress_Store, TriggerAddress_AMO])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def trigger_addr_type_of_num (arg_ : Nat) : trigger_addr_type :=
  match arg_ with
  | 0 => TriggerAddress_Load
  | 1 => TriggerAddress_Store
  | _ => TriggerAddress_AMO

def num_of_trigger_addr_type (arg_ : trigger_addr_type) : Int :=
  match arg_ with
  | .TriggerAddress_Load => 0
  | .TriggerAddress_Store => 1
  | .TriggerAddress_AMO => 2

def undefined_TDisabled (_ : Unit) : SailM TDisabled := do
  (pure { dmode := ← (do (undefined_bool ()))
          data := ← (do (undefined_bitvector (64 -i 5)))
          tdata2 := ← (do (undefined_bitvector 64))
          textra := ← (do (undefined_TExtra ())) })

def undefined_TDisabled_bits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_TDisabled_bits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_TDisabled_bits_data (v : (BitVec 64)) : (BitVec (64 - 5)) :=
  (Sail.BitVec.extractLsb v (64 -i 6) 0)

def _update_TDisabled_bits_data (v : (BitVec 64)) (x : (BitVec (64 - 5))) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 6) 0 x)

def _update_SContext_data (v : (BitVec 64)) (x : (BitVec 32)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 0 x)

def _update_TData1_data (v : (BitVec 64)) (x : (BitVec (64 - 5))) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 6) 0 x)

def _set_TDisabled_bits_data (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec (64 - 5))) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TDisabled_bits_data r v)

def _get_SContext_data (v : (BitVec 64)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 31 0)

def _get_TData1_data (v : (BitVec 64)) : (BitVec (64 - 5)) :=
  (Sail.BitVec.extractLsb v (64 -i 6) 0)

def _set_SContext_data (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SContext_data r v)

def _set_TData1_data (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec (64 - 5))) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TData1_data r v)

def _get_TDisabled_bits_dmode (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 5) (64 -i 5))

def _update_TDisabled_bits_dmode (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 5) (64 -i 5) x)

def _update_External_Trigger_dmode (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 5) (64 -i 5) x)

def _update_ICount_bits_dmode (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 5) (64 -i 5) x)

def _update_IETrigger_bits_dmode (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 5) (64 -i 5) x)

def _update_MControl6_bits_dmode (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 5) (64 -i 5) x)

def _update_TData1_dmode (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 5) (64 -i 5) x)

def _set_TDisabled_bits_dmode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TDisabled_bits_dmode r v)

def _get_External_Trigger_dmode (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 5) (64 -i 5))

def _get_ICount_bits_dmode (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 5) (64 -i 5))

def _get_IETrigger_bits_dmode (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 5) (64 -i 5))

def _get_MControl6_bits_dmode (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 5) (64 -i 5))

def _get_TData1_dmode (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 5) (64 -i 5))

def _set_External_Trigger_dmode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_External_Trigger_dmode r v)

def _set_ICount_bits_dmode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_dmode r v)

def _set_IETrigger_bits_dmode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_dmode r v)

def _set_MControl6_bits_dmode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_dmode r v)

def _set_TData1_dmode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TData1_dmode r v)

def _get_TDisabled_bits_trig_type (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 4))

def _update_TDisabled_bits_trig_type (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 4) x)

def _update_External_Trigger_trig_type (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 4) x)

def _update_ICount_bits_trig_type (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 4) x)

def _update_IETrigger_bits_trig_type (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 4) x)

def _update_MControl6_bits_trig_type (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 4) x)

def _update_TData1_trig_type (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 4) x)

def _set_TDisabled_bits_trig_type (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TDisabled_bits_trig_type r v)

def _get_External_Trigger_trig_type (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 4))

def _get_ICount_bits_trig_type (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 4))

def _get_IETrigger_bits_trig_type (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 4))

def _get_MControl6_bits_trig_type (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 4))

def _get_TData1_trig_type (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 4))

def _set_External_Trigger_trig_type (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_External_Trigger_trig_type r v)

def _set_ICount_bits_trig_type (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_trig_type r v)

def _set_IETrigger_bits_trig_type (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_trig_type r v)

def _set_MControl6_bits_trig_type (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_trig_type r v)

def _set_TData1_trig_type (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TData1_trig_type r v)

def TDisabled_to_bits (t : TDisabled) : SailM (BitVec 64) := do
  (pure (_update_TDisabled_bits_data
      (_update_TDisabled_bits_dmode
        (_update_TDisabled_bits_trig_type (Mk_TDisabled_bits (zeros (n := 64)))
          (← (trig_type_bits_backwards TT_disabled))) (bool_bit_forwards t.dmode)) t.data))

def undefined_mcontrol_match_info (_ : Unit) : SailM mcontrol_match_info := do
  (pure { tval := ← (do (undefined_bitvector 64))
          is_gva := ← (do (undefined_bool ()))
          hit := ← (do (undefined_Hit ()))
          mvariant := ← (do (undefined_MControl_Variant ()))
          chain_priority := ← (do (undefined_range 0 4))
          priv := ← (do (undefined_Privilege ())) })

def undefined_MControl6_bits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_MControl6_bits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_MControl6_bits_action (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 15 12)

def _update_MControl6_bits_action (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 12 x)

def _update_External_Trigger_action (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_ICount_bits_action (v : (BitVec 64)) (x : (BitVec 6)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 0 x)

def _update_IETrigger_bits_action (v : (BitVec 64)) (x : (BitVec 6)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 0 x)

def _set_MControl6_bits_action (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_action r v)

def _get_External_Trigger_action (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_ICount_bits_action (v : (BitVec 64)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 5 0)

def _get_IETrigger_bits_action (v : (BitVec 64)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 5 0)

def _set_External_Trigger_action (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_External_Trigger_action r v)

def _set_ICount_bits_action (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 6)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_action r v)

def _set_IETrigger_bits_action (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 6)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_action r v)

def _get_MControl6_bits_chain (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _update_MControl6_bits_chain (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _set_MControl6_bits_chain (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_chain r v)

def _get_MControl6_bits_execute (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_MControl6_bits_execute (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_MControl6_bits_execute (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_execute r v)

def _get_MControl6_bits_hit0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _update_MControl6_bits_hit0 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)

def _set_MControl6_bits_hit0 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_hit0 r v)

def _get_MControl6_bits_hit1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)

def _update_MControl6_bits_hit1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 25 25 x)

def _set_MControl6_bits_hit1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_hit1 r v)

def _get_MControl6_bits_load (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_MControl6_bits_load (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_MControl6_bits_load (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_load r v)

def _get_MControl6_bits_m (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _update_MControl6_bits_m (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_ICount_bits_m (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _update_IETrigger_bits_m (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _set_MControl6_bits_m (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_m r v)

def _get_ICount_bits_m (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _get_IETrigger_bits_m (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _set_ICount_bits_m (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_m r v)

def _set_IETrigger_bits_m (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_m r v)

def _get_MControl6_bits_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_MControl6_bits_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_ICount_bits_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_IETrigger_bits_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_MControl6_bits_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_s r v)

def _get_ICount_bits_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_IETrigger_bits_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _set_ICount_bits_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_s r v)

def _set_IETrigger_bits_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_s r v)

def _get_MControl6_bits_select (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)

def _update_MControl6_bits_select (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)

def _update_External_Trigger_select (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 16 x)

def _set_MControl6_bits_select (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_select r v)

def _get_External_Trigger_select (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)

def _set_External_Trigger_select (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_External_Trigger_select r v)

def _get_MControl6_bits_size (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 18 16)

def _update_MControl6_bits_size (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 16 x)

def _set_MControl6_bits_size (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_size r v)

def _get_MControl6_bits_store (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _update_MControl6_bits_store (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_MControl6_bits_store (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_store r v)

def _get_MControl6_bits_t_match (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 10 7)

def _update_MControl6_bits_t_match (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 7 x)

def _set_MControl6_bits_t_match (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_t_match r v)

def _get_MControl6_bits_u (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_MControl6_bits_u (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_ICount_bits_u (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_IETrigger_bits_u (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _set_MControl6_bits_u (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_u r v)

def _get_ICount_bits_u (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_IETrigger_bits_u (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _set_ICount_bits_u (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_u r v)

def _set_IETrigger_bits_u (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_u r v)

def _get_MControl6_bits_uncertain (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)

def _update_MControl6_bits_uncertain (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 26 26 x)

def _set_MControl6_bits_uncertain (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_uncertain r v)

def _get_MControl6_bits_uncertainen (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _update_MControl6_bits_uncertainen (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_MControl6_bits_uncertainen (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_uncertainen r v)

def _get_MControl6_bits_vs (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _update_MControl6_bits_vs (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 24 24 x)

def _update_ICount_bits_vs (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 26 26 x)

def _update_IETrigger_bits_vs (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 12 12 x)

def _set_MControl6_bits_vs (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_vs r v)

def _get_ICount_bits_vs (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)

def _get_IETrigger_bits_vs (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _set_ICount_bits_vs (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_vs r v)

def _set_IETrigger_bits_vs (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_vs r v)

def _get_MControl6_bits_vu (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _update_MControl6_bits_vu (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)

def _update_ICount_bits_vu (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 25 25 x)

def _update_IETrigger_bits_vu (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _set_MControl6_bits_vu (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MControl6_bits_vu r v)

def _get_ICount_bits_vu (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)

def _get_IETrigger_bits_vu (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _set_ICount_bits_vu (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_vu r v)

def _set_IETrigger_bits_vu (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_vu r v)

def MControl6_to_bits (t : MControl6) : SailM (BitVec 64) := do
  let hit := (hit_bits_backwards t.hit)
  (pure (_update_MControl6_bits_load
      (_update_MControl6_bits_store
        (_update_MControl6_bits_execute
          (_update_MControl6_bits_u
            (_update_MControl6_bits_s
              (_update_MControl6_bits_uncertainen
                (_update_MControl6_bits_m
                  (_update_MControl6_bits_t_match
                    (_update_MControl6_bits_chain
                      (_update_MControl6_bits_action
                        (_update_MControl6_bits_size
                          (_update_MControl6_bits_select
                            (_update_MControl6_bits_hit0
                              (_update_MControl6_bits_vu
                                (_update_MControl6_bits_vs
                                  (_update_MControl6_bits_hit1
                                    (_update_MControl6_bits_uncertain
                                      (_update_MControl6_bits_dmode
                                        (_update_MControl6_bits_trig_type
                                          (Mk_MControl6_bits (zeros (n := 64)))
                                          (← (trig_type_bits_backwards TT_mcontrol6)))
                                        (bool_bit_forwards t.dmode)) (bool_bit_forwards t.uncertain))
                                    (BitVec.join1 [(BitVec.access hit 1)]))
                                  (bool_bit_forwards t.modes.vs)) (bool_bit_forwards t.modes.vu))
                              (BitVec.join1 [(BitVec.access hit 0)]))
                            (compare_select_bits_backwards t.select))
                          (trig_match_size_backwards t.size))
                        (Sail.BitVec.extractLsb (trig_action_backwards t.action) 3 0))
                      (bool_bit_forwards t.chain)) (trig_match_val_backwards t.t_match))
                  (bool_bit_forwards t.modes.m)) (bool_bit_forwards t.uncertainen))
              (bool_bit_forwards t.modes.s)) (bool_bit_forwards t.modes.u))
          (bool_bit_forwards t.execute)) (bool_bit_forwards t.store)) (bool_bit_forwards t.load)))

def undefined_ICount_bits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_ICount_bits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_ICount_bits_count (v : (BitVec 64)) : (BitVec 14) :=
  (Sail.BitVec.extractLsb v 23 10)

def _update_ICount_bits_count (v : (BitVec 64)) (x : (BitVec 14)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 10 x)

def _set_ICount_bits_count (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 14)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_count r v)

def _get_ICount_bits_hit (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _update_ICount_bits_hit (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 24 24 x)

def _update_External_Trigger_hit (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 6) (64 -i 6) x)

def _update_IETrigger_bits_hit (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 6) (64 -i 6) x)

def _set_ICount_bits_hit (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_hit r v)

def _get_External_Trigger_hit (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 6) (64 -i 6))

def _get_IETrigger_bits_hit (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 6) (64 -i 6))

def _set_External_Trigger_hit (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_External_Trigger_hit r v)

def _set_IETrigger_bits_hit (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_hit r v)

def _get_ICount_bits_pending (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _update_ICount_bits_pending (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _set_ICount_bits_pending (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ICount_bits_pending r v)

def ICount_to_bits (t : ICount) : SailM (BitVec 64) := do
  (pure (_update_ICount_bits_action
      (_update_ICount_bits_u
        (_update_ICount_bits_s
          (_update_ICount_bits_pending
            (_update_ICount_bits_m
              (_update_ICount_bits_count
                (_update_ICount_bits_hit
                  (_update_ICount_bits_vu
                    (_update_ICount_bits_vs
                      (_update_ICount_bits_dmode
                        (_update_ICount_bits_trig_type (Mk_ICount_bits (zeros (n := 64)))
                          (← (trig_type_bits_backwards TT_icount))) (bool_bit_forwards t.dmode))
                      (bool_bit_forwards t.modes.vs)) (bool_bit_forwards t.modes.vu))
                  (bool_bit_forwards t.hit)) t.count) (bool_bit_forwards t.modes.m))
            (bool_bit_forwards t.pending)) (bool_bit_forwards t.modes.s))
        (bool_bit_forwards t.modes.u)) (zero_extend (m := 6) (trig_action_backwards t.action))))

def undefined_IETrigger_bits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_IETrigger_bits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_IETrigger_bits_nmi (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _update_IETrigger_bits_nmi (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _set_IETrigger_bits_nmi (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_IETrigger_bits_nmi r v)

def ITrigger_to_bits (t : ITrigger) : SailM (BitVec 64) := do
  (pure (_update_IETrigger_bits_action
      (_update_IETrigger_bits_u
        (_update_IETrigger_bits_s
          (_update_IETrigger_bits_m
            (_update_IETrigger_bits_nmi
              (_update_IETrigger_bits_vu
                (_update_IETrigger_bits_vs
                  (_update_IETrigger_bits_hit
                    (_update_IETrigger_bits_dmode
                      (_update_IETrigger_bits_trig_type (Mk_IETrigger_bits (zeros (n := 64)))
                        (← (trig_type_bits_backwards TT_itrigger))) (bool_bit_forwards t.dmode))
                    (bool_bit_forwards t.hit)) (bool_bit_forwards t.modes.vs))
                (bool_bit_forwards t.modes.vu)) (bool_bit_forwards t.nmi))
            (bool_bit_forwards t.modes.m)) (bool_bit_forwards t.modes.s))
        (bool_bit_forwards t.modes.u)) (zero_extend (m := 6) (trig_action_backwards t.action))))

def ETrigger_to_bits (t : ETrigger) : SailM (BitVec 64) := do
  (pure (_update_IETrigger_bits_action
      (_update_IETrigger_bits_u
        (_update_IETrigger_bits_s
          (_update_IETrigger_bits_m
            (_update_IETrigger_bits_nmi
              (_update_IETrigger_bits_vu
                (_update_IETrigger_bits_vs
                  (_update_IETrigger_bits_hit
                    (_update_IETrigger_bits_dmode
                      (_update_IETrigger_bits_trig_type (Mk_IETrigger_bits (zeros (n := 64)))
                        (← (trig_type_bits_backwards TT_etrigger))) (bool_bit_forwards t.dmode))
                    (bool_bit_forwards t.hit)) (bool_bit_forwards t.modes.vs))
                (bool_bit_forwards t.modes.vu)) 0#1) (bool_bit_forwards t.modes.m))
          (bool_bit_forwards t.modes.s)) (bool_bit_forwards t.modes.u))
      (zero_extend (m := 6) (trig_action_backwards t.action))))

def trigger_name (t : Trigger) : String :=
  match t with
  | .T_disabled _ => "disabled"
  | .T_icount _ => "icount"
  | .T_itrigger _ => "itrigger"
  | .T_etrigger _ => "etrigger"
  | .T_mcontrol6 s =>
    (HAppend.hAppend "mcontrol6 (chain="
      (HAppend.hAppend (BitVec.toFormatted (bool_bit_forwards s.chain)) ")"))

def trigger_type_of_trigger (t : Trigger) : Trig_Type :=
  match t with
  | .T_disabled _ => TT_disabled
  | .T_icount _ => TT_icount
  | .T_itrigger _ => TT_itrigger
  | .T_etrigger _ => TT_etrigger
  | .T_mcontrol6 _ => TT_mcontrol6

def trig_reset_val : Trigger :=
  (T_disabled
    { dmode := false
      data := (zeros (n := (64 -i 5)))
      tdata2 := (zeros (n := 64))
      textra := (make_trigger_textra disabled_textra_config (zeros (n := 64))) })

def tdata1_of_trigger (t : Trigger) : SailM (BitVec 64) := do
  match t with
  | .T_disabled s => (TDisabled_to_bits s)
  | .T_icount s => (ICount_to_bits s)
  | .T_itrigger s => (ITrigger_to_bits s)
  | .T_etrigger s => (ETrigger_to_bits s)
  | .T_mcontrol6 s => (MControl6_to_bits s)

def tdata2_of_trigger (t : Trigger) : (BitVec 64) :=
  match t with
  | .T_disabled s => s.tdata2
  | .T_icount s => s.tdata2
  | .T_itrigger s => s.tdata2
  | .T_etrigger s => s.tdata2
  | .T_mcontrol6 s => s.tdata2

def textra_of_trigger (t : Trigger) : TExtra :=
  match t with
  | .T_disabled s => s.textra
  | .T_icount s => s.textra
  | .T_itrigger s => s.textra
  | .T_etrigger s => s.textra
  | .T_mcontrol6 s => s.textra

def tdata3_of_trigger (t : Trigger) : (BitVec 64) :=
  (TExtra_to_bits (textra_of_trigger t))

def trigger_is_in_chain (t : Trigger) : Bool :=
  match t with
  | .T_mcontrol6 s => s.chain
  | _ => false

def undefined_TInfo (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_TInfo (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_TInfo_info (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _update_TInfo_info (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)

def _set_TInfo_info (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TInfo_info r v)

def _get_TInfo_version (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 31 24)

def _update_TInfo_version (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 24 x)

def _set_TInfo_version (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TInfo_version r v)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def tinfo_at_idx (idx : Nat) : SailM (BitVec 64) := do
  (pure (_update_TInfo_info (_update_TInfo_version (Mk_TInfo (zeros (n := 64))) 0x01#8)
      (← (info_at_index idx configured_triggers))))

def undefined_TData1 (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_TData1 (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_TControl (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_TControl (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_TControl_mpte (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_TControl_mpte (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_TControl_mpte (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TControl_mpte r v)

def _get_TControl_mte (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_TControl_mte (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _set_TControl_mte (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_TControl_mte r v)

def undefined_SContext (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_SContext (v : (BitVec 64)) : (BitVec 64) :=
  v

def undefined_MContext (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_MContext (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_MContext_hcontext (v : (BitVec 64)) : (BitVec 14) :=
  (Sail.BitVec.extractLsb v 13 0)

def _update_MContext_hcontext (v : (BitVec 64)) (x : (BitVec 14)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 13 0 x)

def _set_MContext_hcontext (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 14)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MContext_hcontext r v)

def undefined_External_Trigger (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_External_Trigger (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_External_Trigger_intctl (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _update_External_Trigger_intctl (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)

def _set_External_Trigger_intctl (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_External_Trigger_intctl r v)

