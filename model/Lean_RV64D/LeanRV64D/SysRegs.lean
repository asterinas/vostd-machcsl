import LeanRV64D.LeanRV64D
import LeanRV64D.Flow
import LeanRV64D.Arith
import LeanRV64D.HexBits
import LeanRV64D.Prelude
import LeanRV64D.Errors
import LeanRV64D.PmTypes
import LeanRV64D.IsaVersion
import LeanRV64D.Xlen
import LeanRV64D.MemAddrtype
import LeanRV64D.PlatformConfig
import LeanRV64D.Types
import LeanRV64D.Callbacks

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

def undefined_Misa (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _update_Misa_A (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_PTE_Flags_A (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_Pmpcfg_ent_A (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 4 3 x)

def _set_Misa_A (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_A r v)

def _get_PTE_Flags_A (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_Pmpcfg_ent_A (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 4 3)

def _set_PTE_Flags_A (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Flags_A r v)

def _set_Pmpcfg_ent_A (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Pmpcfg_ent_A r v)

def _update_Misa_B (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_Misa_B (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_B r v)

def _update_Misa_C (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_Hstateen0_C (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_Sstateen0_C (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_Misa_C (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_C r v)

def _get_Hstateen0_C (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_Sstateen0_C (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _set_Hstateen0_C (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstateen0_C r v)

def _set_Mstateen0_C (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstateen0_C r v)

def _set_Sstateen0_C (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstateen0_C r v)

def _update_Misa_D (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_PTE_Flags_D (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_Misa_D (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_D r v)

def _get_PTE_Flags_D (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _set_PTE_Flags_D (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Flags_D r v)

def _get_Misa_E (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_Misa_E (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_Misa_E (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_E r v)

def _update_Misa_F (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_Misa_F (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_F r v)

def _get_Misa_G (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _update_Misa_G (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_PTE_Flags_G (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_Misa_G (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_G r v)

def _get_PTE_Flags_G (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _set_PTE_Flags_G (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Flags_G r v)

def _update_Misa_H (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_Misa_H (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_H r v)

def _update_Misa_I (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _set_Misa_I (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_I r v)

def _get_Misa_J (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _update_Misa_J (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _set_Misa_J (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_J r v)

def _get_Misa_K (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _update_Misa_K (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _set_Misa_K (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_K r v)

def _get_Misa_L (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _update_Misa_L (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_Pmpcfg_ent_L (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_Misa_L (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_L r v)

def _get_Pmpcfg_ent_L (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _set_Pmpcfg_ent_L (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Pmpcfg_ent_L r v)

def _update_Misa_M (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 12 12 x)

def _set_Misa_M (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_M r v)

def _set_Misa_MXL (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_MXL r v)

def _get_Misa_N (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 13 13)

def _update_Misa_N (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 13 13 x)

def _update_PTE_Ext_N (v : (BitVec 10)) (x : (BitVec 1)) : (BitVec 10) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _set_Misa_N (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_N r v)

def _get_PTE_Ext_N (v : (BitVec 10)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _set_PTE_Ext_N (r_ref : (RegisterRef (BitVec 10))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Ext_N r v)

def _get_Misa_O (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 14 14)

def _update_Misa_O (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 14 14 x)

def _set_Misa_O (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_O r v)

def _get_Misa_P (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)

def _update_Misa_P (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 15 x)

def _set_Misa_P (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_P r v)

def _get_Misa_Q (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)

def _update_Misa_Q (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 16 x)

def _set_Misa_Q (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_Q r v)

def _get_Misa_R (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _update_Misa_R (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)

def _update_PTE_Flags_R (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_Pmpcfg_ent_R (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_Misa_R (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_R r v)

def _get_PTE_Flags_R (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_Pmpcfg_ent_R (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _set_PTE_Flags_R (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Flags_R r v)

def _set_Pmpcfg_ent_R (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Pmpcfg_ent_R r v)

def _update_Misa_S (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)

def _set_Misa_S (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_S r v)

def _get_Misa_T (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)

def _update_Misa_T (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 19 x)

def _set_Misa_T (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_T r v)

def _update_Misa_U (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 20 x)

def _update_PTE_Flags_U (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_Misa_U (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_U r v)

def _get_PTE_Flags_U (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _set_PTE_Flags_U (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Flags_U r v)

def _update_Misa_V (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)

def _update_PTE_Flags_V (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_Misa_V (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_V r v)

def _get_PTE_Flags_V (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _set_PTE_Flags_V (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Flags_V r v)

def _get_Misa_W (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _update_Misa_W (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)

def _update_PTE_Flags_W (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_Pmpcfg_ent_W (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_Misa_W (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_W r v)

def _get_PTE_Flags_W (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_Pmpcfg_ent_W (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _set_PTE_Flags_W (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Flags_W r v)

def _set_Pmpcfg_ent_W (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Pmpcfg_ent_W r v)

def _get_Misa_X (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _update_Misa_X (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)

def _update_PTE_Flags_X (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_Pmpcfg_ent_X (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_Misa_X (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_X r v)

def _get_PTE_Flags_X (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_Pmpcfg_ent_X (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _set_PTE_Flags_X (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_PTE_Flags_X r v)

def _set_Pmpcfg_ent_X (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Pmpcfg_ent_X r v)

def _get_Misa_Y (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _update_Misa_Y (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 24 24 x)

def _set_Misa_Y (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_Y r v)

def _get_Misa_Z (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)

def _update_Misa_Z (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 25 25 x)

def _set_Misa_Z (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Misa_Z r v)

def sys_hgatp_sv32x4_supported : Bool := false

def sys_hgatp_sv39x4_supported : Bool := true

def sys_hgatp_sv48x4_supported : Bool := true

def sys_hgatp_sv57x4_supported : Bool := true

def sys_vsatp_sv32_supported : Bool := false

def sys_vsatp_sv39_supported : Bool := true

def sys_vsatp_sv48_supported : Bool := true

def sys_vsatp_sv57_supported : Bool := true

def sys_misaligned_load_writes_tinst : Bool := true

def sys_load_access_fault_writes_tinst : Bool := true

def sys_load_page_fault_writes_tinst : Bool := true

def sys_load_guest_page_fault_writes_tinst : Bool := true

def sys_misaligned_samo_writes_tinst : Bool := true

def sys_samo_access_fault_writes_tinst : Bool := true

def sys_samo_page_fault_writes_tinst : Bool := true

def sys_samo_guest_page_fault_writes_tinst : Bool := true

def sys_guest_page_fault_writes_htval : Bool := true

def sys_implicit_vs_pte_access_sets_gstage_d : Bool := false

def sys_writable_hpm_counters : (BitVec 32) := 0b11111111111111111111111111111111#32

def ext_veto_disable_C (_ : Unit) : Bool :=
  false

def legalize_misa (m : (BitVec 64)) (v : (BitVec 64)) : SailM (BitVec 64) := do
  let v := (Mk_Misa v)
  let A :=
    if ((hartSupports Ext_A) : Bool)
    then (_get_Misa_A v)
    else 0#1
  let B :=
    if ((hartSupports Ext_B) : Bool)
    then (_get_Misa_B v)
    else 0#1
  let C :=
    if ((hartSupports Ext_C) : Bool)
    then (_get_Misa_C v)
    else 0#1
  let M :=
    if ((hartSupports Ext_M) : Bool)
    then (_get_Misa_M v)
    else 0#1
  let F :=
    if ((hartSupports Ext_F) : Bool)
    then (_get_Misa_F v)
    else 0#1
  let D :=
    if (((hartSupports Ext_D) && (F == 1#1)) : Bool)
    then (_get_Misa_D v)
    else 0#1
  let V :=
    if (((hartSupports Ext_V) && ((F == 1#1) && (D == 1#1))) : Bool)
    then (_get_Misa_V v)
    else 0#1
  let U :=
    if ((hartSupports Ext_U) : Bool)
    then (_get_Misa_U v)
    else 0#1
  let S :=
    if (((hartSupports Ext_S) && (U == 1#1)) : Bool)
    then (_get_Misa_S v)
    else 0#1
  let H :=
    if (((hartSupports Ext_H) && ((S == 1#1) && (U == 1#1))) : Bool)
    then (_get_Misa_H v)
    else 0#1
  if ((←((pure (C == 0#1)) <&&> (do
       ((pure ((_get_Misa_C m) == 1#1)) <&&> (do
         (pure (((BitVec.access (← readReg nextPC) 1) == 1#1) || (ext_veto_disable_C ())))))))) : Bool)
  then (pure m)
  else
    (pure (_update_Misa_E
        (_update_Misa_I
          (_update_Misa_V
            (_update_Misa_U
              (_update_Misa_S
                (_update_Misa_M
                  (_update_Misa_H
                    (_update_Misa_F
                      (_update_Misa_D (_update_Misa_C (_update_Misa_B (_update_Misa_A m A) B) C) D)
                      F) H) M) S) U) V) (bool_to_bit (not base_E_enabled)))
        (bool_to_bit base_E_enabled)))

def csr_name_map_backwards (arg_ : String) : SailM (BitVec 12) := do
  let head_exp_ := arg_
  match (← (do
    match head_exp_ with
    | "misa" => (pure (some 0x301#12))
    | "mstatus" => (pure (some 0x300#12))
    | "mstatush" => (pure (some 0x310#12))
    | "hstatus" => (pure (some 0x600#12))
    | "mseccfg" => (pure (some 0x747#12))
    | "mseccfgh" => (pure (some 0x757#12))
    | "menvcfg" => (pure (some 0x30A#12))
    | "menvcfgh" => (pure (some 0x31A#12))
    | "senvcfg" => (pure (some 0x10A#12))
    | "henvcfg" => (pure (some 0x60A#12))
    | "henvcfgh" => (pure (some 0x61A#12))
    | "mcause" => (pure (some 0x342#12))
    | "mtval" => (pure (some 0x343#12))
    | "mscratch" => (pure (some 0x340#12))
    | "scounteren" => (pure (some 0x106#12))
    | "hcounteren" => (pure (some 0x606#12))
    | "mcounteren" => (pure (some 0x306#12))
    | "mcountinhibit" => (pure (some 0x320#12))
    | "scountinhibit" => (pure (some 0x120#12))
    | "mvendorid" => (pure (some 0xF11#12))
    | "marchid" => (pure (some 0xF12#12))
    | "mimpid" => (pure (some 0xF13#12))
    | "mhartid" => (pure (some 0xF14#12))
    | "mconfigptr" => (pure (some 0xF15#12))
    | "mtinst" => (pure (some 0x34A#12))
    | "mtval2" => (pure (some 0x34B#12))
    | "htimedelta" => (pure (some 0x605#12))
    | "htimedeltah" => (pure (some 0x615#12))
    | "htval" => (pure (some 0x643#12))
    | "htinst" => (pure (some 0x64A#12))
    | "vsstatus" => (pure (some 0x200#12))
    | "sstatus" => (pure (some 0x100#12))
    | "vsscratch" => (pure (some 0x240#12))
    | "vscause" => (pure (some 0x242#12))
    | "vstval" => (pure (some 0x243#12))
    | "sscratch" => (pure (some 0x140#12))
    | "scause" => (pure (some 0x142#12))
    | "stval" => (pure (some 0x143#12))
    | "hgeie" => (pure (some 0x607#12))
    | "hgeip" => (pure (some 0xE12#12))
    | "mie" => (pure (some 0x304#12))
    | "mip" => (pure (some 0x344#12))
    | "medeleg" => (pure (some 0x302#12))
    | "medelegh" => (pure (some 0x312#12))
    | "mideleg" => (pure (some 0x303#12))
    | "hvip" => (pure (some 0x645#12))
    | "hie" => (pure (some 0x604#12))
    | "hip" => (pure (some 0x644#12))
    | "hedeleg" => (pure (some 0x602#12))
    | "hideleg" => (pure (some 0x603#12))
    | "hedelegh" => (pure (some 0x612#12))
    | "sip" => (pure (some 0x144#12))
    | "sie" => (pure (some 0x104#12))
    | "vsie" => (pure (some 0x204#12))
    | "vsip" => (pure (some 0x244#12))
    | "mcycle" => (pure (some 0xB00#12))
    | "minstret" => (pure (some 0xB02#12))
    | "mcycleh" => (pure (some 0xB80#12))
    | "minstreth" => (pure (some 0xB82#12))
    | "mhpmevent3" => (pure (some 0x323#12))
    | "mhpmevent4" => (pure (some 0x324#12))
    | "mhpmevent5" => (pure (some 0x325#12))
    | "mhpmevent6" => (pure (some 0x326#12))
    | "mhpmevent7" => (pure (some 0x327#12))
    | "mhpmevent8" => (pure (some 0x328#12))
    | "mhpmevent9" => (pure (some 0x329#12))
    | "mhpmevent10" => (pure (some 0x32A#12))
    | "mhpmevent11" => (pure (some 0x32B#12))
    | "mhpmevent12" => (pure (some 0x32C#12))
    | "mhpmevent13" => (pure (some 0x32D#12))
    | "mhpmevent14" => (pure (some 0x32E#12))
    | "mhpmevent15" => (pure (some 0x32F#12))
    | "mhpmevent16" => (pure (some 0x330#12))
    | "mhpmevent17" => (pure (some 0x331#12))
    | "mhpmevent18" => (pure (some 0x332#12))
    | "mhpmevent19" => (pure (some 0x333#12))
    | "mhpmevent20" => (pure (some 0x334#12))
    | "mhpmevent21" => (pure (some 0x335#12))
    | "mhpmevent22" => (pure (some 0x336#12))
    | "mhpmevent23" => (pure (some 0x337#12))
    | "mhpmevent24" => (pure (some 0x338#12))
    | "mhpmevent25" => (pure (some 0x339#12))
    | "mhpmevent26" => (pure (some 0x33A#12))
    | "mhpmevent27" => (pure (some 0x33B#12))
    | "mhpmevent28" => (pure (some 0x33C#12))
    | "mhpmevent29" => (pure (some 0x33D#12))
    | "mhpmevent30" => (pure (some 0x33E#12))
    | "mhpmevent31" => (pure (some 0x33F#12))
    | "mhpmcounter3" => (pure (some 0xB03#12))
    | "mhpmcounter4" => (pure (some 0xB04#12))
    | "mhpmcounter5" => (pure (some 0xB05#12))
    | "mhpmcounter6" => (pure (some 0xB06#12))
    | "mhpmcounter7" => (pure (some 0xB07#12))
    | "mhpmcounter8" => (pure (some 0xB08#12))
    | "mhpmcounter9" => (pure (some 0xB09#12))
    | "mhpmcounter10" => (pure (some 0xB0A#12))
    | "mhpmcounter11" => (pure (some 0xB0B#12))
    | "mhpmcounter12" => (pure (some 0xB0C#12))
    | "mhpmcounter13" => (pure (some 0xB0D#12))
    | "mhpmcounter14" => (pure (some 0xB0E#12))
    | "mhpmcounter15" => (pure (some 0xB0F#12))
    | "mhpmcounter16" => (pure (some 0xB10#12))
    | "mhpmcounter17" => (pure (some 0xB11#12))
    | "mhpmcounter18" => (pure (some 0xB12#12))
    | "mhpmcounter19" => (pure (some 0xB13#12))
    | "mhpmcounter20" => (pure (some 0xB14#12))
    | "mhpmcounter21" => (pure (some 0xB15#12))
    | "mhpmcounter22" => (pure (some 0xB16#12))
    | "mhpmcounter23" => (pure (some 0xB17#12))
    | "mhpmcounter24" => (pure (some 0xB18#12))
    | "mhpmcounter25" => (pure (some 0xB19#12))
    | "mhpmcounter26" => (pure (some 0xB1A#12))
    | "mhpmcounter27" => (pure (some 0xB1B#12))
    | "mhpmcounter28" => (pure (some 0xB1C#12))
    | "mhpmcounter29" => (pure (some 0xB1D#12))
    | "mhpmcounter30" => (pure (some 0xB1E#12))
    | "mhpmcounter31" => (pure (some 0xB1F#12))
    | "mhpmcounter3h" => (pure (some 0xB83#12))
    | "mhpmcounter4h" => (pure (some 0xB84#12))
    | "mhpmcounter5h" => (pure (some 0xB85#12))
    | "mhpmcounter6h" => (pure (some 0xB86#12))
    | "mhpmcounter7h" => (pure (some 0xB87#12))
    | "mhpmcounter8h" => (pure (some 0xB88#12))
    | "mhpmcounter9h" => (pure (some 0xB89#12))
    | "mhpmcounter10h" => (pure (some 0xB8A#12))
    | "mhpmcounter11h" => (pure (some 0xB8B#12))
    | "mhpmcounter12h" => (pure (some 0xB8C#12))
    | "mhpmcounter13h" => (pure (some 0xB8D#12))
    | "mhpmcounter14h" => (pure (some 0xB8E#12))
    | "mhpmcounter15h" => (pure (some 0xB8F#12))
    | "mhpmcounter16h" => (pure (some 0xB90#12))
    | "mhpmcounter17h" => (pure (some 0xB91#12))
    | "mhpmcounter18h" => (pure (some 0xB92#12))
    | "mhpmcounter19h" => (pure (some 0xB93#12))
    | "mhpmcounter20h" => (pure (some 0xB94#12))
    | "mhpmcounter21h" => (pure (some 0xB95#12))
    | "mhpmcounter22h" => (pure (some 0xB96#12))
    | "mhpmcounter23h" => (pure (some 0xB97#12))
    | "mhpmcounter24h" => (pure (some 0xB98#12))
    | "mhpmcounter25h" => (pure (some 0xB99#12))
    | "mhpmcounter26h" => (pure (some 0xB9A#12))
    | "mhpmcounter27h" => (pure (some 0xB9B#12))
    | "mhpmcounter28h" => (pure (some 0xB9C#12))
    | "mhpmcounter29h" => (pure (some 0xB9D#12))
    | "mhpmcounter30h" => (pure (some 0xB9E#12))
    | "mhpmcounter31h" => (pure (some 0xB9F#12))
    | "vstvec" => (pure (some 0x205#12))
    | "vsepc" => (pure (some 0x241#12))
    | "stvec" => (pure (some 0x105#12))
    | "sepc" => (pure (some 0x141#12))
    | "mtvec" => (pure (some 0x305#12))
    | "mepc" => (pure (some 0x341#12))
    | "pmpcfg0" => (pure (some 0x3A0#12))
    | "pmpcfg1" => (pure (some 0x3A1#12))
    | "pmpcfg2" => (pure (some 0x3A2#12))
    | "pmpcfg3" => (pure (some 0x3A3#12))
    | "pmpcfg4" => (pure (some 0x3A4#12))
    | "pmpcfg5" => (pure (some 0x3A5#12))
    | "pmpcfg6" => (pure (some 0x3A6#12))
    | "pmpcfg7" => (pure (some 0x3A7#12))
    | "pmpcfg8" => (pure (some 0x3A8#12))
    | "pmpcfg9" => (pure (some 0x3A9#12))
    | "pmpcfg10" => (pure (some 0x3AA#12))
    | "pmpcfg11" => (pure (some 0x3AB#12))
    | "pmpcfg12" => (pure (some 0x3AC#12))
    | "pmpcfg13" => (pure (some 0x3AD#12))
    | "pmpcfg14" => (pure (some 0x3AE#12))
    | "pmpcfg15" => (pure (some 0x3AF#12))
    | "pmpaddr0" => (pure (some 0x3B0#12))
    | "pmpaddr1" => (pure (some 0x3B1#12))
    | "pmpaddr2" => (pure (some 0x3B2#12))
    | "pmpaddr3" => (pure (some 0x3B3#12))
    | "pmpaddr4" => (pure (some 0x3B4#12))
    | "pmpaddr5" => (pure (some 0x3B5#12))
    | "pmpaddr6" => (pure (some 0x3B6#12))
    | "pmpaddr7" => (pure (some 0x3B7#12))
    | "pmpaddr8" => (pure (some 0x3B8#12))
    | "pmpaddr9" => (pure (some 0x3B9#12))
    | "pmpaddr10" => (pure (some 0x3BA#12))
    | "pmpaddr11" => (pure (some 0x3BB#12))
    | "pmpaddr12" => (pure (some 0x3BC#12))
    | "pmpaddr13" => (pure (some 0x3BD#12))
    | "pmpaddr14" => (pure (some 0x3BE#12))
    | "pmpaddr15" => (pure (some 0x3BF#12))
    | "pmpaddr16" => (pure (some 0x3C0#12))
    | "pmpaddr17" => (pure (some 0x3C1#12))
    | "pmpaddr18" => (pure (some 0x3C2#12))
    | "pmpaddr19" => (pure (some 0x3C3#12))
    | "pmpaddr20" => (pure (some 0x3C4#12))
    | "pmpaddr21" => (pure (some 0x3C5#12))
    | "pmpaddr22" => (pure (some 0x3C6#12))
    | "pmpaddr23" => (pure (some 0x3C7#12))
    | "pmpaddr24" => (pure (some 0x3C8#12))
    | "pmpaddr25" => (pure (some 0x3C9#12))
    | "pmpaddr26" => (pure (some 0x3CA#12))
    | "pmpaddr27" => (pure (some 0x3CB#12))
    | "pmpaddr28" => (pure (some 0x3CC#12))
    | "pmpaddr29" => (pure (some 0x3CD#12))
    | "pmpaddr30" => (pure (some 0x3CE#12))
    | "pmpaddr31" => (pure (some 0x3CF#12))
    | "pmpaddr32" => (pure (some 0x3D0#12))
    | "pmpaddr33" => (pure (some 0x3D1#12))
    | "pmpaddr34" => (pure (some 0x3D2#12))
    | "pmpaddr35" => (pure (some 0x3D3#12))
    | "pmpaddr36" => (pure (some 0x3D4#12))
    | "pmpaddr37" => (pure (some 0x3D5#12))
    | "pmpaddr38" => (pure (some 0x3D6#12))
    | "pmpaddr39" => (pure (some 0x3D7#12))
    | "pmpaddr40" => (pure (some 0x3D8#12))
    | "pmpaddr41" => (pure (some 0x3D9#12))
    | "pmpaddr42" => (pure (some 0x3DA#12))
    | "pmpaddr43" => (pure (some 0x3DB#12))
    | "pmpaddr44" => (pure (some 0x3DC#12))
    | "pmpaddr45" => (pure (some 0x3DD#12))
    | "pmpaddr46" => (pure (some 0x3DE#12))
    | "pmpaddr47" => (pure (some 0x3DF#12))
    | "pmpaddr48" => (pure (some 0x3E0#12))
    | "pmpaddr49" => (pure (some 0x3E1#12))
    | "pmpaddr50" => (pure (some 0x3E2#12))
    | "pmpaddr51" => (pure (some 0x3E3#12))
    | "pmpaddr52" => (pure (some 0x3E4#12))
    | "pmpaddr53" => (pure (some 0x3E5#12))
    | "pmpaddr54" => (pure (some 0x3E6#12))
    | "pmpaddr55" => (pure (some 0x3E7#12))
    | "pmpaddr56" => (pure (some 0x3E8#12))
    | "pmpaddr57" => (pure (some 0x3E9#12))
    | "pmpaddr58" => (pure (some 0x3EA#12))
    | "pmpaddr59" => (pure (some 0x3EB#12))
    | "pmpaddr60" => (pure (some 0x3EC#12))
    | "pmpaddr61" => (pure (some 0x3ED#12))
    | "pmpaddr62" => (pure (some 0x3EE#12))
    | "pmpaddr63" => (pure (some 0x3EF#12))
    | "fflags" => (pure (some 0x001#12))
    | "frm" => (pure (some 0x002#12))
    | "fcsr" => (pure (some 0x003#12))
    | "vstart" => (pure (some 0x008#12))
    | "vxsat" => (pure (some 0x009#12))
    | "vxrm" => (pure (some 0x00A#12))
    | "vcsr" => (pure (some 0x00F#12))
    | "vl" => (pure (some 0xC20#12))
    | "vtype" => (pure (some 0xC21#12))
    | "vlenb" => (pure (some 0xC22#12))
    | "mcyclecfg" => (pure (some 0x321#12))
    | "mcyclecfgh" => (pure (some 0x721#12))
    | "minstretcfg" => (pure (some 0x322#12))
    | "minstretcfgh" => (pure (some 0x722#12))
    | "tselect" => (pure (some 0x7A0#12))
    | "tdata1" => (pure (some 0x7A1#12))
    | "tdata2" => (pure (some 0x7A2#12))
    | "tdata3" => (pure (some 0x7A3#12))
    | "tinfo" => (pure (some 0x7A4#12))
    | "tcontrol" => (pure (some 0x7A5#12))
    | "scontext" => (pure (some 0x5A8#12))
    | "mcontext" => (pure (some 0x7A8#12))
    | "hcontext" => (pure (some 0x6A8#12))
    | "mstateen0" => (pure (some 0x30C#12))
    | "mstateen1" => (pure (some 0x30D#12))
    | "mstateen2" => (pure (some 0x30E#12))
    | "mstateen3" => (pure (some 0x30F#12))
    | "mstateen0h" => (pure (some 0x31C#12))
    | "mstateen1h" => (pure (some 0x31D#12))
    | "mstateen2h" => (pure (some 0x31E#12))
    | "mstateen3h" => (pure (some 0x31F#12))
    | "hstateen0" => (pure (some 0x60C#12))
    | "hstateen1" => (pure (some 0x60D#12))
    | "hstateen2" => (pure (some 0x60E#12))
    | "hstateen3" => (pure (some 0x60F#12))
    | "hstateen0h" => (pure (some 0x61C#12))
    | "hstateen1h" => (pure (some 0x61D#12))
    | "hstateen2h" => (pure (some 0x61E#12))
    | "hstateen3h" => (pure (some 0x61F#12))
    | "sstateen0" => (pure (some 0x10C#12))
    | "sstateen1" => (pure (some 0x10D#12))
    | "sstateen2" => (pure (some 0x10E#12))
    | "sstateen3" => (pure (some 0x10F#12))
    | "hgatp" => (pure (some 0x680#12))
    | "vsatp" => (pure (some 0x280#12))
    | "satp" => (pure (some 0x180#12))
    | "seed" => (pure (some 0x015#12))
    | "hpmcounter3" => (pure (some 0xC03#12))
    | "hpmcounter4" => (pure (some 0xC04#12))
    | "hpmcounter5" => (pure (some 0xC05#12))
    | "hpmcounter6" => (pure (some 0xC06#12))
    | "hpmcounter7" => (pure (some 0xC07#12))
    | "hpmcounter8" => (pure (some 0xC08#12))
    | "hpmcounter9" => (pure (some 0xC09#12))
    | "hpmcounter10" => (pure (some 0xC0A#12))
    | "hpmcounter11" => (pure (some 0xC0B#12))
    | "hpmcounter12" => (pure (some 0xC0C#12))
    | "hpmcounter13" => (pure (some 0xC0D#12))
    | "hpmcounter14" => (pure (some 0xC0E#12))
    | "hpmcounter15" => (pure (some 0xC0F#12))
    | "hpmcounter16" => (pure (some 0xC10#12))
    | "hpmcounter17" => (pure (some 0xC11#12))
    | "hpmcounter18" => (pure (some 0xC12#12))
    | "hpmcounter19" => (pure (some 0xC13#12))
    | "hpmcounter20" => (pure (some 0xC14#12))
    | "hpmcounter21" => (pure (some 0xC15#12))
    | "hpmcounter22" => (pure (some 0xC16#12))
    | "hpmcounter23" => (pure (some 0xC17#12))
    | "hpmcounter24" => (pure (some 0xC18#12))
    | "hpmcounter25" => (pure (some 0xC19#12))
    | "hpmcounter26" => (pure (some 0xC1A#12))
    | "hpmcounter27" => (pure (some 0xC1B#12))
    | "hpmcounter28" => (pure (some 0xC1C#12))
    | "hpmcounter29" => (pure (some 0xC1D#12))
    | "hpmcounter30" => (pure (some 0xC1E#12))
    | "hpmcounter31" => (pure (some 0xC1F#12))
    | "hpmcounter3h" => (pure (some 0xC83#12))
    | "hpmcounter4h" => (pure (some 0xC84#12))
    | "hpmcounter5h" => (pure (some 0xC85#12))
    | "hpmcounter6h" => (pure (some 0xC86#12))
    | "hpmcounter7h" => (pure (some 0xC87#12))
    | "hpmcounter8h" => (pure (some 0xC88#12))
    | "hpmcounter9h" => (pure (some 0xC89#12))
    | "hpmcounter10h" => (pure (some 0xC8A#12))
    | "hpmcounter11h" => (pure (some 0xC8B#12))
    | "hpmcounter12h" => (pure (some 0xC8C#12))
    | "hpmcounter13h" => (pure (some 0xC8D#12))
    | "hpmcounter14h" => (pure (some 0xC8E#12))
    | "hpmcounter15h" => (pure (some 0xC8F#12))
    | "hpmcounter16h" => (pure (some 0xC90#12))
    | "hpmcounter17h" => (pure (some 0xC91#12))
    | "hpmcounter18h" => (pure (some 0xC92#12))
    | "hpmcounter19h" => (pure (some 0xC93#12))
    | "hpmcounter20h" => (pure (some 0xC94#12))
    | "hpmcounter21h" => (pure (some 0xC95#12))
    | "hpmcounter22h" => (pure (some 0xC96#12))
    | "hpmcounter23h" => (pure (some 0xC97#12))
    | "hpmcounter24h" => (pure (some 0xC98#12))
    | "hpmcounter25h" => (pure (some 0xC99#12))
    | "hpmcounter26h" => (pure (some 0xC9A#12))
    | "hpmcounter27h" => (pure (some 0xC9B#12))
    | "hpmcounter28h" => (pure (some 0xC9C#12))
    | "hpmcounter29h" => (pure (some 0xC9D#12))
    | "hpmcounter30h" => (pure (some 0xC9E#12))
    | "hpmcounter31h" => (pure (some 0xC9F#12))
    | "mhpmevent3h" => (pure (some 0x723#12))
    | "mhpmevent4h" => (pure (some 0x724#12))
    | "mhpmevent5h" => (pure (some 0x725#12))
    | "mhpmevent6h" => (pure (some 0x726#12))
    | "mhpmevent7h" => (pure (some 0x727#12))
    | "mhpmevent8h" => (pure (some 0x728#12))
    | "mhpmevent9h" => (pure (some 0x729#12))
    | "mhpmevent10h" => (pure (some 0x72A#12))
    | "mhpmevent11h" => (pure (some 0x72B#12))
    | "mhpmevent12h" => (pure (some 0x72C#12))
    | "mhpmevent13h" => (pure (some 0x72D#12))
    | "mhpmevent14h" => (pure (some 0x72E#12))
    | "mhpmevent15h" => (pure (some 0x72F#12))
    | "mhpmevent16h" => (pure (some 0x730#12))
    | "mhpmevent17h" => (pure (some 0x731#12))
    | "mhpmevent18h" => (pure (some 0x732#12))
    | "mhpmevent19h" => (pure (some 0x733#12))
    | "mhpmevent20h" => (pure (some 0x734#12))
    | "mhpmevent21h" => (pure (some 0x735#12))
    | "mhpmevent22h" => (pure (some 0x736#12))
    | "mhpmevent23h" => (pure (some 0x737#12))
    | "mhpmevent24h" => (pure (some 0x738#12))
    | "mhpmevent25h" => (pure (some 0x739#12))
    | "mhpmevent26h" => (pure (some 0x73A#12))
    | "mhpmevent27h" => (pure (some 0x73B#12))
    | "mhpmevent28h" => (pure (some 0x73C#12))
    | "mhpmevent29h" => (pure (some 0x73D#12))
    | "mhpmevent30h" => (pure (some 0x73E#12))
    | "mhpmevent31h" => (pure (some 0x73F#12))
    | "scountovf" => (pure (some 0xDA0#12))
    | "stimecmp" => (pure (some 0x14D#12))
    | "stimecmph" => (pure (some 0x15D#12))
    | "vstimecmp" => (pure (some 0x24D#12))
    | "vstimecmph" => (pure (some 0x25D#12))
    | "miselect" => (pure (some 0x350#12))
    | "mireg" => (pure (some 0x351#12))
    | "mireg2" => (pure (some 0x352#12))
    | "mireg3" => (pure (some 0x353#12))
    | "mireg4" => (pure (some 0x355#12))
    | "mireg5" => (pure (some 0x356#12))
    | "mireg6" => (pure (some 0x357#12))
    | "siselect" => (pure (some 0x150#12))
    | "sireg" => (pure (some 0x151#12))
    | "sireg2" => (pure (some 0x152#12))
    | "sireg3" => (pure (some 0x153#12))
    | "sireg4" => (pure (some 0x155#12))
    | "sireg5" => (pure (some 0x156#12))
    | "sireg6" => (pure (some 0x157#12))
    | "vsiselect" => (pure (some 0x250#12))
    | "vsireg" => (pure (some 0x251#12))
    | "vsireg2" => (pure (some 0x252#12))
    | "vsireg3" => (pure (some 0x253#12))
    | "vsireg4" => (pure (some 0x255#12))
    | "vsireg5" => (pure (some 0x256#12))
    | "vsireg6" => (pure (some 0x257#12))
    | "ssp" => (pure (some 0x011#12))
    | "cycle" => (pure (some 0xC00#12))
    | "time" => (pure (some 0xC01#12))
    | "instret" => (pure (some 0xC02#12))
    | "cycleh" => (pure (some 0xC80#12))
    | "timeh" => (pure (some 0xC81#12))
    | "instreth" => (pure (some 0xC82#12))
    | "srmcfg" => (pure (some 0x181#12))
    | mapping0_ =>
      (do
        if ((hex_bits_12_backwards_matches mapping0_) : Bool)
        then
          (do
            match ((← (hex_bits_12_backwards mapping0_)) : BitVec 12) with
            | reg => (pure (some reg)))
        else (pure none)))) with
  | .some result => (pure result)
  | _ =>
    (do
      sail_assert false "Pattern match failure at unknown location"
      throw Error.Exit)

def _get_Mstatus_TVM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def feature_enabled_for_priv (p : Privilege) (machine_enable_bit : (BitVec 1)) (supervisor_enable_bit : (BitVec 1)) (hypervisor_enable_bit : (BitVec 1)) : SailM FeatureEnabledResult := do
  match p with
  | .Machine => (pure FEATURE_ENABLED)
  | .Supervisor =>
    (if ((machine_enable_bit == 1#1) : Bool)
    then (pure FEATURE_ENABLED)
    else (pure FEATURE_ILLEGAL))
  | .User =>
    (do
      if ((←((pure (machine_enable_bit == 1#1)) <&&> (do
           (pure ((not (← (currentlyEnabled Ext_S))) || (supervisor_enable_bit == 1#1)))))) : Bool)
      then (pure FEATURE_ENABLED)
      else (pure FEATURE_ILLEGAL))
  | .VirtualSupervisor =>
    (if ((machine_enable_bit == 0#1) : Bool)
    then (pure FEATURE_ILLEGAL)
    else
    (if ((hypervisor_enable_bit == 0#1) : Bool)
    then (pure FEATURE_VIRTUAL)
    else (pure FEATURE_ENABLED)))
  | .VirtualUser =>
    (if ((machine_enable_bit == 0#1) : Bool)
    then (pure FEATURE_ILLEGAL)
    else
    (if (((hypervisor_enable_bit == 0#1) || (supervisor_enable_bit == 0#1)) : Bool)
    then (pure FEATURE_VIRTUAL)
    else (pure FEATURE_ENABLED)))

/-- Type quantifiers: index : Nat, 0 ≤ index ∧ index ≤ 31 -/
def counter_enabled (index : Nat) (priv : Privilege) : SailM Bool := do
  match (← (feature_enabled_for_priv priv (BitVec.access (← readReg mcounteren) index)
      (BitVec.access (← readReg scounteren) index) (BitVec.access (← readReg hcounteren) index))) with
  | .FEATURE_ENABLED => (pure true)
  | _ => (pure false)

/-- Type quantifiers: arg2 : Nat, 1 ≤ arg2 ∧ arg2 ≤ 6 -/
def indirect_reg_implemented (arg0 : IregType) (arg1 : (BitVec 64)) (arg2 : Nat) : SailM Bool := do
  let merge_var := (arg0, arg1, arg2)
  match (merge_var : (_ × BitVec 64 × _)) with
  | (.Sireg, sel, i) =>
    (do
      if ((((BitVec.toNatInt 0x40#8) ≤b (BitVec.toNatInt sel)) && (((BitVec.toNatInt sel) ≤b (BitVec.toNatInt
               0x5F#8)) : Bool)) : Bool)
      then
        (do
          let state_exists ← (( do
            match (((Sail.BitVec.extractLsb sel 7 0), i) : (BitVec 8 × _)) with
            | (0x40, 1) => (currentlyEnabled Ext_Zicntr)
            | (0x40, 2) => (currentlyEnabled Ext_Smcntrpmf)
            | (0x40, 4) => ((pure (xlen == 32)) <&&> (do (currentlyEnabled Ext_Zicntr)))
            | (0x40, 5) => ((pure (xlen == 32)) <&&> (do (currentlyEnabled Ext_Smcntrpmf)))
            | (0x41, _) => (pure false)
            | (0x42, 1) => (currentlyEnabled Ext_Zicntr)
            | (0x42, 2) => (currentlyEnabled Ext_Smcntrpmf)
            | (0x42, 4) => ((pure (xlen == 32)) <&&> (do (currentlyEnabled Ext_Zicntr)))
            | (0x42, 5) => ((pure (xlen == 32)) <&&> (do (currentlyEnabled Ext_Smcntrpmf)))
            | (_, 1) => (currentlyEnabled Ext_Zihpm)
            | (_, 2) => (currentlyEnabled Ext_Zihpm)
            | (_, 4) => ((pure (xlen == 32)) <&&> (do (currentlyEnabled Ext_Zihpm)))
            | (_, 5) => ((pure (xlen == 32)) <&&> (do (currentlyEnabled Ext_Sscofpmf)))
            | _ => (pure false) ) : SailM Bool )
          ((currentlyEnabled Ext_Ssccfg) <&&> (do
            ((pure ((_get_MEnvcfg_CDE (← readReg menvcfg)) == 1#1)) <&&> (do
              (pure (((BitVec.access (← readReg mcounteren)
                      (BitVec.toNatInt (Sail.BitVec.extractLsb sel 4 0))) == 1#1) && state_exists)))))))
      else
        (match ((Sireg, sel, i) : (_ × BitVec 64 × _)) with
        | (_, _, _) => (pure false)))
  | (_, _, _) => (pure false)

def _get_Hstatus_VTVM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def is_satp_accessible (priv : Privilege) : SailM Bool := do
  match priv with
  | .Machine => (pure (hartSupports Ext_S))
  | .Supervisor => (pure ((_get_Mstatus_TVM (← readReg mstatus)) == 0#1))
  | .VirtualSupervisor => (pure ((_get_Hstatus_VTVM (← readReg hstatus)) == 0#1))
  | .User => (pure false)
  | .VirtualUser => (pure false)

def is_ssp_accessible (priv : Privilege) : SailM Bool := do
  ((currentlyEnabled Ext_Zicfiss) <&&> (do
    match priv with
    | .Machine => (pure true)
    | .Supervisor => (pure ((_get_MEnvcfg_SSE (← readReg menvcfg)) == 1#1))
    | .User =>
      ((pure ((_get_MEnvcfg_SSE (← readReg menvcfg)) == 1#1)) <&&> (do
        ((pure ((_get_SEnvcfg_SSE (← (read_senvcfg ()))) == 1#1)) <||> (do
          (pure (not (← (currentlyEnabled Ext_S))))))))
    | .VirtualSupervisor =>
      ((pure ((_get_MEnvcfg_SSE (← readReg menvcfg)) == 1#1)) <&&> (do
        (pure ((_get_HEnvcfg_SSE (← (read_henvcfg ()))) == 1#1))))
    | .VirtualUser =>
      ((pure ((_get_MEnvcfg_SSE (← readReg menvcfg)) == 1#1)) <&&> (do
        ((pure ((_get_HEnvcfg_SSE (← (read_henvcfg ()))) == 1#1)) <&&> (do
          (pure ((_get_SEnvcfg_SSE (← (read_senvcfg ()))) == 1#1))))))))

def _get_Counteren_TM (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def is_stimecmp_accessible (priv : Privilege) : SailM Bool := do
  ((currentlyEnabled Ext_S) <&&> (do
    ((currentlyEnabled Ext_Sstc) <&&> (do
      match priv with
      | .Machine => (pure true)
      | .Supervisor =>
        ((pure ((_get_Counteren_TM (← readReg mcounteren)) == 1#1)) <&&> (do
          (pure ((_get_MEnvcfg_STCE (← readReg menvcfg)) == 1#1))))
      | .User => (pure false)
      | .VirtualSupervisor =>
        ((pure ((_get_Counteren_TM (← readReg mcounteren)) == 1#1)) <&&> (do
          ((pure ((_get_MEnvcfg_STCE (← readReg menvcfg)) == 1#1)) <&&> (do
            ((pure ((_get_Counteren_TM (← readReg hcounteren)) == 1#1)) <&&> (do
              (pure ((_get_HEnvcfg_STCE (← (read_henvcfg ()))) == 1#1))))))))
      | .VirtualUser => (pure false)))))

def is_vstimecmp_accessible (priv : Privilege) : SailM Bool := do
  ((currentlyEnabled Ext_H) <&&> (do
    ((currentlyEnabled Ext_Sstc) <&&> (do
      ((pure (priv == Machine)) <||> (do
        ((pure ((_get_Counteren_TM (← readReg mcounteren)) == 1#1)) <&&> (do
          (pure ((_get_MEnvcfg_STCE (← readReg menvcfg)) == 1#1))))))))))

/-- Type quantifiers: i : Nat, 1 ≤ i ∧ i ≤ 6 -/
def sireg_accessible (i : Nat) : SailM Bool := do
  if ((← (inVirtualPrivilege ())) : Bool)
  then (indirect_reg_implemented Vsireg (← readReg vsiselect) i)
  else (indirect_reg_implemented Sireg (← readReg siselect) i)

/-- Type quantifiers: i : Nat, 1 ≤ i ∧ i ≤ 6 -/
def vsireg_accessible (i : Nat) : SailM Bool := do
  ((pure (not (← (inVirtualPrivilege ())))) <&&> (do
    (indirect_reg_implemented Vsireg (← readReg vsiselect) i)))

def sys_pmp_count : Int := 16

def is_CSR_accessible (b__0 : (BitVec 12)) (g__41 : Privilege) (g__42 : CSRAccessType) : SailM Bool := do
  if ((b__0 == (0x301#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0x300#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0x310#12 : (BitVec 12))) : Bool)
  then (pure (mstatush_is_defined && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x600#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x747#12 : (BitVec 12))) : Bool)
  then
    ((pure mseccfg_csrs_are_defined) <&&> (do
      ((currentlyEnabled Ext_Zkr) <||> (do
        ((pure (hartSupports Ext_Zicfilp)) <||> (do
          (currentlyEnabled Ext_Smmpm)))))))
  else
  (do
  if ((b__0 == (0x757#12 : (BitVec 12))) : Bool)
  then
    ((pure mseccfg_csrs_are_defined) <&&> (do
      (pure (((← (currentlyEnabled Ext_Zkr)) || (hartSupports Ext_Zicfilp)) && (xlen == 32)))))
  else
  (do
  if ((b__0 == (0x30A#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_U)) && xenvcfg_csrs_are_defined))
  else
  (do
  if ((b__0 == (0x31A#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_U)) && ((xlen == 32) && xenvcfg_csrs_are_defined)))
  else
  (do
  if ((b__0 == (0x10A#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_S)) && xenvcfg_csrs_are_defined))
  else
  (do
  if ((b__0 == (0x60A#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x61A#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_H)) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x342#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0x343#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0x340#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0x106#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x606#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x306#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_U)
  else
  (do
  if ((b__0 == (0x320#12 : (BitVec 12))) : Bool)
  then (pure plat_have_mcountinhibit)
  else
  (do
  if ((b__0 == (0x120#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Ssccfg) <&&> (do
      (pure (((_get_MEnvcfg_CDE (← readReg menvcfg)) == 1#1) && (bne g__41 VirtualSupervisor)))))
  else
  (do
  if ((b__0 == (0xF11#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0xF12#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0xF13#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0xF14#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0xF15#12 : (BitVec 12))) : Bool)
  then (pure mconfigptr_is_defined)
  else
  (do
  if ((b__0 == (0x34A#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x34B#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_H)) || (hartSupports Ext_Ssdbltrp)))
  else
  (do
  if ((b__0 == (0x605#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x615#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_H)) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x643#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x64A#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x200#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x100#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x240#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x242#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x243#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x140#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x142#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x143#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x607#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0xE12#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x304#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0x344#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0x302#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x312#12 : (BitVec 12))) : Bool)
  then
    ((pure delegh_csrs_are_defined) <&&> (do
      (pure ((← (currentlyEnabled Ext_S)) && (xlen == 32)))))
  else
  (do
  if ((b__0 == (0x303#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x645#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x604#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x644#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x602#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x612#12 : (BitVec 12))) : Bool)
  then
    ((pure delegh_csrs_are_defined) <&&> (do
      (pure ((← (currentlyEnabled Ext_H)) && (xlen == 32)))))
  else
  (do
  if ((b__0 == (0x603#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x144#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x104#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x204#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x244#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0xB00#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0xB02#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0xB80#12 : (BitVec 12))) : Bool)
  then (pure (xlen == 32))
  else
  (do
  if ((b__0 == (0xB82#12 : (BitVec 12))) : Bool)
  then (pure (xlen == 32))
  else
  (do
  if ((((Sail.BitVec.extractLsb b__0 11 5) == (0b0011001#7 : (BitVec 7))) && (let index : (BitVec 5) :=
         (Sail.BitVec.extractLsb b__0 4 0)
       ((BitVec.toNatInt index) ≥b 3) : Bool)) : Bool)
  then (pure true)
  else
  (do
  if ((((Sail.BitVec.extractLsb b__0 11 5) == (0b1011000#7 : (BitVec 7))) && (let index : (BitVec 5) :=
         (Sail.BitVec.extractLsb b__0 4 0)
       ((BitVec.toNatInt index) ≥b 3) : Bool)) : Bool)
  then (pure true)
  else
  (do
  if ((((Sail.BitVec.extractLsb b__0 11 5) == (0b1011100#7 : (BitVec 7))) && (let index : (BitVec 5) :=
         (Sail.BitVec.extractLsb b__0 4 0)
       ((BitVec.toNatInt index) ≥b 3) : Bool)) : Bool)
  then (pure (xlen == 32))
  else
  (do
  if ((b__0 == (0x205#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x241#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x105#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x141#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_S)
  else
  (do
  if ((b__0 == (0x305#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if ((b__0 == (0x341#12 : (BitVec 12))) : Bool)
  then (pure true)
  else
  (do
  if (((Sail.BitVec.extractLsb b__0 11 4) == (0x3A#8 : (BitVec 8))) : Bool)
  then
    (let idx : (BitVec 4) := (Sail.BitVec.extractLsb b__0 3 0)
    (pure ((sys_pmp_count >b (4 *i (BitVec.toNatInt idx))) && (((BitVec.access idx 0) == 0#1) || (xlen == 32)))))
  else
  (do
  if (((Sail.BitVec.extractLsb b__0 11 4) == (0x3B#8 : (BitVec 8))) : Bool)
  then
    (let idx : (BitVec 4) := (Sail.BitVec.extractLsb b__0 3 0)
    (pure (sys_pmp_count >b (BitVec.toNatInt (0b00#2 +++ idx)))))
  else
  (do
  if (((Sail.BitVec.extractLsb b__0 11 4) == (0x3C#8 : (BitVec 8))) : Bool)
  then
    (let idx : (BitVec 4) := (Sail.BitVec.extractLsb b__0 3 0)
    (pure (sys_pmp_count >b (BitVec.toNatInt (0b01#2 +++ idx)))))
  else
  (do
  if (((Sail.BitVec.extractLsb b__0 11 4) == (0x3D#8 : (BitVec 8))) : Bool)
  then
    (let idx : (BitVec 4) := (Sail.BitVec.extractLsb b__0 3 0)
    (pure (sys_pmp_count >b (BitVec.toNatInt (0b10#2 +++ idx)))))
  else
  (do
  if (((Sail.BitVec.extractLsb b__0 11 4) == (0x3E#8 : (BitVec 8))) : Bool)
  then
    (let idx : (BitVec 4) := (Sail.BitVec.extractLsb b__0 3 0)
    (pure (sys_pmp_count >b (BitVec.toNatInt (0b11#2 +++ idx)))))
  else
  (do
  if ((b__0 == (0x001#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_F)) || (hartSupports Ext_Zfinx)))
  else
  (do
  if ((b__0 == (0x002#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_F)) || (hartSupports Ext_Zfinx)))
  else
  (do
  if ((b__0 == (0x003#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_F)) || (hartSupports Ext_Zfinx)))
  else
  (do
  if ((b__0 == (0x008#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Zve32x)
  else
  (do
  if ((b__0 == (0x009#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Zve32x)
  else
  (do
  if ((b__0 == (0x00A#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Zve32x)
  else
  (do
  if ((b__0 == (0x00F#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Zve32x)
  else
  (do
  if ((b__0 == (0xC20#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Zve32x)
  else
  (do
  if ((b__0 == (0xC21#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Zve32x)
  else
  (do
  if ((b__0 == (0xC22#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Zve32x)
  else
  (do
  if ((b__0 == (0x321#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Smcntrpmf)
  else
  (do
  if ((b__0 == (0x721#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_Smcntrpmf)) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x322#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Smcntrpmf)
  else
  (do
  if ((b__0 == (0x722#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_Smcntrpmf)) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x7A0#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Sdtrig)
  else
  (do
  if ((b__0 == (0x7A1#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Sdtrig)
  else
  (do
  if ((b__0 == (0x7A2#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Sdtrig)
  else
  (do
  if ((b__0 == (0x7A3#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_Sdtrig)) && sdtrig_has_textra))
  else
  (do
  if ((b__0 == (0x7A4#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Sdtrig)
  else
  (do
  if ((b__0 == (0x7A5#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_Sdtrig)) && sdtrig_has_tcontrol))
  else
  (do
  if ((b__0 == (0x5A8#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_Sdtrig)) && sdtrig_has_scontext))
  else
  (do
  if ((b__0 == (0x7A8#12 : (BitVec 12))) : Bool)
  then (pure ((← (currentlyEnabled Ext_Sdtrig)) && (sdtrig_has_mcontext || sdtrig_has_hcontext)))
  else
  (do
  if ((b__0 == (0x6A8#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Sdtrig) <&&> (do
      (pure ((← (currentlyEnabled Ext_H)) && sdtrig_has_hcontext))))
  else
  (do
  if ((b__0 == (0x30C#12 : (BitVec 12))) : Bool)
  then (pure (is_mstateen_accessible ()))
  else
  (do
  if ((b__0 == (0x30D#12 : (BitVec 12))) : Bool)
  then (pure (is_mstateen_accessible ()))
  else
  (do
  if ((b__0 == (0x30E#12 : (BitVec 12))) : Bool)
  then (pure (is_mstateen_accessible ()))
  else
  (do
  if ((b__0 == (0x30F#12 : (BitVec 12))) : Bool)
  then (pure (is_mstateen_accessible ()))
  else
  (do
  if ((b__0 == (0x31C#12 : (BitVec 12))) : Bool)
  then (pure ((is_mstateen_accessible ()) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x31D#12 : (BitVec 12))) : Bool)
  then (pure ((is_mstateen_accessible ()) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x31E#12 : (BitVec 12))) : Bool)
  then (pure ((is_mstateen_accessible ()) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x31F#12 : (BitVec 12))) : Bool)
  then (pure ((is_mstateen_accessible ()) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x60C#12 : (BitVec 12))) : Bool)
  then (is_hstateen_accessible ())
  else
  (do
  if ((b__0 == (0x60D#12 : (BitVec 12))) : Bool)
  then (is_hstateen_accessible ())
  else
  (do
  if ((b__0 == (0x60E#12 : (BitVec 12))) : Bool)
  then (is_hstateen_accessible ())
  else
  (do
  if ((b__0 == (0x60F#12 : (BitVec 12))) : Bool)
  then (is_hstateen_accessible ())
  else
  (do
  if ((b__0 == (0x61C#12 : (BitVec 12))) : Bool)
  then ((pure (xlen == 32)) <&&> (do (is_hstateen_accessible ())))
  else
  (do
  if ((b__0 == (0x61D#12 : (BitVec 12))) : Bool)
  then ((pure (xlen == 32)) <&&> (do (is_hstateen_accessible ())))
  else
  (do
  if ((b__0 == (0x61E#12 : (BitVec 12))) : Bool)
  then ((pure (xlen == 32)) <&&> (do (is_hstateen_accessible ())))
  else
  (do
  if ((b__0 == (0x61F#12 : (BitVec 12))) : Bool)
  then ((pure (xlen == 32)) <&&> (do (is_hstateen_accessible ())))
  else
  (do
  if ((b__0 == (0x10C#12 : (BitVec 12))) : Bool)
  then (is_sstateen_accessible ())
  else
  (do
  if ((b__0 == (0x10D#12 : (BitVec 12))) : Bool)
  then (is_sstateen_accessible ())
  else
  (do
  if ((b__0 == (0x10E#12 : (BitVec 12))) : Bool)
  then (is_sstateen_accessible ())
  else
  (do
  if ((b__0 == (0x10F#12 : (BitVec 12))) : Bool)
  then (is_sstateen_accessible ())
  else
  (do
  if ((b__0 == (0x680#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_H) <&&> (do
      ((pure (g__41 == Machine)) <||> (do
        ((pure (g__41 == Supervisor)) <&&> (do
          (pure ((_get_Mstatus_TVM (← readReg mstatus)) == 0#1))))))))
  else
  (do
  if ((b__0 == (0x280#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_H)
  else
  (do
  if ((b__0 == (0x180#12 : (BitVec 12))) : Bool)
  then (is_satp_accessible g__41)
  else
  (do
  if ((b__0 == (0x015#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Zkr) <&&> (do
      ((pure (bne g__42 CSRRead)) <&&> (do
        match g__41 with
        | .Machine => (pure true)
        | .User => (pure ((_get_Seccfg_USEED (← readReg mseccfg)) == 1#1))
        | .Supervisor => (pure ((_get_Seccfg_SSEED (← readReg mseccfg)) == 1#1))
        | .VirtualSupervisor => (pure false)
        | .VirtualUser => (pure false)))))
  else
  (do
  if ((((Sail.BitVec.extractLsb b__0 11 5) == (0b1100000#7 : (BitVec 7))) && (let index : (BitVec 5) :=
         (Sail.BitVec.extractLsb b__0 4 0)
       ((BitVec.toNatInt index) ≥b 3) : Bool)) : Bool)
  then
    (do
      let index : (BitVec 5) := (Sail.BitVec.extractLsb b__0 4 0)
      ((currentlyEnabled Ext_Zihpm) <&&> (do
        (counter_enabled (BitVec.toNatInt index) g__41))))
  else
  (do
  if ((((Sail.BitVec.extractLsb b__0 11 5) == (0b1100100#7 : (BitVec 7))) && (let index : (BitVec 5) :=
         (Sail.BitVec.extractLsb b__0 4 0)
       ((BitVec.toNatInt index) ≥b 3) : Bool)) : Bool)
  then
    (do
      let index : (BitVec 5) := (Sail.BitVec.extractLsb b__0 4 0)
      ((currentlyEnabled Ext_Zihpm) <&&> (do
        ((pure (xlen == 32)) <&&> (do
          (counter_enabled (BitVec.toNatInt index) g__41))))))
  else
  (do
  if ((((Sail.BitVec.extractLsb b__0 11 5) == (0b0111001#7 : (BitVec 7))) && (let index : (BitVec 5) :=
         (Sail.BitVec.extractLsb b__0 4 0)
       ((BitVec.toNatInt index) ≥b 3) : Bool)) : Bool)
  then (pure ((← (currentlyEnabled Ext_Sscofpmf)) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0xDA0#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Sscofpmf) <&&> (do
      ((currentlyEnabled Ext_S) <&&> (do
        (pure (not
            (←((pure (g__41 == VirtualSupervisor)) <&&> (do
              (pure ((_get_MEnvcfg_CDE (← readReg menvcfg)) == 1#1)))))))))))
  else
  (do
  if ((b__0 == (0x14D#12 : (BitVec 12))) : Bool)
  then (is_stimecmp_accessible g__41)
  else
  (do
  if ((b__0 == (0x15D#12 : (BitVec 12))) : Bool)
  then (pure ((← (is_stimecmp_accessible g__41)) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x24D#12 : (BitVec 12))) : Bool)
  then (is_vstimecmp_accessible g__41)
  else
  (do
  if ((b__0 == (0x25D#12 : (BitVec 12))) : Bool)
  then (pure ((← (is_vstimecmp_accessible g__41)) && (xlen == 32)))
  else
  (do
  if ((b__0 == (0x350#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Smcsrind)
  else
  (do
  if ((b__0 == (0x351#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Smcsrind) <&&> (do
      (indirect_reg_implemented Mireg (← readReg miselect) 1)))
  else
  (do
  if ((b__0 == (0x352#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Smcsrind) <&&> (do
      (indirect_reg_implemented Mireg (← readReg miselect) 2)))
  else
  (do
  if ((b__0 == (0x353#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Smcsrind) <&&> (do
      (indirect_reg_implemented Mireg (← readReg miselect) 3)))
  else
  (do
  if ((b__0 == (0x355#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Smcsrind) <&&> (do
      (indirect_reg_implemented Mireg (← readReg miselect) 4)))
  else
  (do
  if ((b__0 == (0x356#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Smcsrind) <&&> (do
      (indirect_reg_implemented Mireg (← readReg miselect) 5)))
  else
  (do
  if ((b__0 == (0x357#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Smcsrind) <&&> (do
      (indirect_reg_implemented Mireg (← readReg miselect) 6)))
  else
  (do
  if ((b__0 == (0x150#12 : (BitVec 12))) : Bool)
  then (currentlyEnabled Ext_Sscsrind)
  else
  (do
  if ((b__0 == (0x151#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Sscsrind) <&&> (do (sireg_accessible 1)))
  else
  (do
  if ((b__0 == (0x152#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Sscsrind) <&&> (do (sireg_accessible 2)))
  else
  (do
  if ((b__0 == (0x153#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Sscsrind) <&&> (do (sireg_accessible 3)))
  else
  (do
  if ((b__0 == (0x155#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Sscsrind) <&&> (do (sireg_accessible 4)))
  else
  (do
  if ((b__0 == (0x156#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Sscsrind) <&&> (do (sireg_accessible 5)))
  else
  (do
  if ((b__0 == (0x157#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Sscsrind) <&&> (do (sireg_accessible 6)))
  else
  (do
  if ((b__0 == (0x250#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Sscsrind) <&&> (do (currentlyEnabled Ext_H)))
  else
  (do
  if ((b__0 == (0x251#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Sscsrind) <&&> (do
      ((currentlyEnabled Ext_H) <&&> (do
        (vsireg_accessible 1)))))
  else
  (do
  if ((b__0 == (0x252#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Sscsrind) <&&> (do
      ((currentlyEnabled Ext_H) <&&> (do
        (vsireg_accessible 2)))))
  else
  (do
  if ((b__0 == (0x253#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Sscsrind) <&&> (do
      ((currentlyEnabled Ext_H) <&&> (do
        (vsireg_accessible 3)))))
  else
  (do
  if ((b__0 == (0x255#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Sscsrind) <&&> (do
      ((currentlyEnabled Ext_H) <&&> (do
        (vsireg_accessible 4)))))
  else
  (do
  if ((b__0 == (0x256#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Sscsrind) <&&> (do
      ((currentlyEnabled Ext_H) <&&> (do
        (vsireg_accessible 5)))))
  else
  (do
  if ((b__0 == (0x257#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Sscsrind) <&&> (do
      ((currentlyEnabled Ext_H) <&&> (do
        (vsireg_accessible 6)))))
  else
  (do
  if ((b__0 == (0x011#12 : (BitVec 12))) : Bool)
  then (is_ssp_accessible g__41)
  else
  (do
  if ((b__0 == (0xC00#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Zicntr) <&&> (do (counter_enabled 0 g__41)))
  else
  (do
  if ((b__0 == (0xC01#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Zicntr) <&&> (do (counter_enabled 1 g__41)))
  else
  (do
  if ((b__0 == (0xC02#12 : (BitVec 12))) : Bool)
  then ((currentlyEnabled Ext_Zicntr) <&&> (do (counter_enabled 2 g__41)))
  else
  (do
  if ((b__0 == (0xC80#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Zicntr) <&&> (do
      ((pure (xlen == 32)) <&&> (do
        (counter_enabled 0 g__41)))))
  else
  (do
  if ((b__0 == (0xC81#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Zicntr) <&&> (do
      ((pure (xlen == 32)) <&&> (do
        (counter_enabled 1 g__41)))))
  else
  (do
  if ((b__0 == (0xC82#12 : (BitVec 12))) : Bool)
  then
    ((currentlyEnabled Ext_Zicntr) <&&> (do
      ((pure (xlen == 32)) <&&> (do
        (counter_enabled 2 g__41)))))
  else
  (do
  if ((b__0 == (0x181#12 : (BitVec 12))) : Bool)
  then
    (pure ((← (currentlyEnabled Ext_Ssqosid)) && ((bne g__41 VirtualSupervisor) && (bne g__41
            VirtualUser))))
  else (pure false)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def Mk_Medeleg (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_Medeleg_Breakpoint (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_Medeleg_Fetch_GPage_Fault (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _get_Medeleg_Load_GPage_Fault (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)

def _get_Medeleg_SAMO_GPage_Fault (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_Medeleg_VSEnvCall (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_Medeleg_Virtual_Instr (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _update_Medeleg_Breakpoint (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_Medeleg_Double_Trap (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 16 x)

def _update_Medeleg_Fetch_GPage_Fault (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 20 x)

def _update_Medeleg_Load_GPage_Fault (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)

def _update_Medeleg_MEnvCall (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_Medeleg_SAMO_GPage_Fault (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)

def _update_Medeleg_VSEnvCall (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _update_Medeleg_Virtual_Instr (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)

def legalize_medeleg (_o : (BitVec 64)) (v : (BitVec 64)) : SailM (BitVec 64) := do
  let v := (Mk_Medeleg (v &&& plat_medeleg_delegatable_bits))
  (pure (_update_Medeleg_Breakpoint
      (_update_Medeleg_MEnvCall
        (_update_Medeleg_Double_Trap
          (_update_Medeleg_VSEnvCall
            (_update_Medeleg_Fetch_GPage_Fault
              (_update_Medeleg_Load_GPage_Fault
                (_update_Medeleg_Virtual_Instr
                  (_update_Medeleg_SAMO_GPage_Fault v
                    (← (do
                      if ((← (currentlyEnabled Ext_H)) : Bool)
                      then (pure (_get_Medeleg_SAMO_GPage_Fault v))
                      else (pure 0#1))))
                  (← (do
                    if ((← (currentlyEnabled Ext_H)) : Bool)
                    then (pure (_get_Medeleg_Virtual_Instr v))
                    else (pure 0#1))))
                (← (do
                  if ((← (currentlyEnabled Ext_H)) : Bool)
                  then (pure (_get_Medeleg_Load_GPage_Fault v))
                  else (pure 0#1))))
              (← (do
                if ((← (currentlyEnabled Ext_H)) : Bool)
                then (pure (_get_Medeleg_Fetch_GPage_Fault v))
                else (pure 0#1))))
            (← (do
              if ((← (currentlyEnabled Ext_H)) : Bool)
              then (pure (_get_Medeleg_VSEnvCall v))
              else (pure 0#1)))) 0#1) 0#1)
      (← (do
        if (((← (currentlyEnabled Ext_Sdtrig)) && (sdtrig_breakpoint_reentrancy == Use_tcontrol)) : Bool)
        then (pure 0#1)
        else (pure (_get_Medeleg_Breakpoint v))))))

def update_medeleg_for_misa (_ : Unit) : SailM Unit := do
  writeReg medeleg (← (legalize_medeleg (← readReg medeleg) (← readReg medeleg)))
  let csr_reg ← do (csr_name_map_backwards "medeleg")
  if ((← (is_CSR_accessible csr_reg Machine CSRWrite)) : Bool)
  then
    (pure (long_csr_write_callback csr_reg (← (csr_name_map_backwards "medelegh"))
        (← readReg medeleg)))
  else (pure ())

def update_menvcfg_for_misa (_ : Unit) : SailM Unit := do
  writeReg menvcfg (← (legalize_menvcfg (← readReg menvcfg) (← readReg menvcfg)))
  let csr_reg ← do (csr_name_map_backwards "menvcfg")
  if ((← (is_CSR_accessible csr_reg Machine CSRWrite)) : Bool)
  then
    (pure (long_csr_write_callback csr_reg (← (csr_name_map_backwards "menvcfgh"))
        (← readReg menvcfg)))
  else (pure ())

def Mk_Minterrupts (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_Minterrupts_LCOFI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 13 13)

def _get_Minterrupts_SEI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _get_Minterrupts_SSI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_Minterrupts_STI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _update_Minterrupts_LCOFI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 13 13 x)

def _update_Minterrupts_SEI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _update_Minterrupts_SGEI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 12 12 x)

def _update_Minterrupts_SSI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_Minterrupts_STI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_Minterrupts_VSEI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _update_Minterrupts_VSSI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_Minterrupts_VSTI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def legalize_mideleg (_o : (BitVec 64)) (v : (BitVec 64)) : SailM (BitVec 64) := do
  let v :=
    (Mk_Minterrupts ((v &&& plat_mideleg_delegatable_bits) ||| plat_mideleg_read_only_one_bits))
  (pure (_update_Minterrupts_SGEI
      (_update_Minterrupts_VSSI
        (_update_Minterrupts_VSTI
          (_update_Minterrupts_VSEI
            (_update_Minterrupts_SSI
              (_update_Minterrupts_STI
                (_update_Minterrupts_SEI
                  (_update_Minterrupts_LCOFI v
                    (← (do
                      if ((← (currentlyEnabled Ext_Sscofpmf)) : Bool)
                      then (pure (_get_Minterrupts_LCOFI v))
                      else (pure 0#1))))
                  (← (do
                    if ((← (currentlyEnabled Ext_S)) : Bool)
                    then (pure (_get_Minterrupts_SEI v))
                    else (pure 0#1))))
                (← (do
                  if ((← (currentlyEnabled Ext_S)) : Bool)
                  then (pure (_get_Minterrupts_STI v))
                  else (pure 0#1))))
              (← (do
                if ((← (currentlyEnabled Ext_S)) : Bool)
                then (pure (_get_Minterrupts_SSI v))
                else (pure 0#1))))
            (← (do
              if ((← (currentlyEnabled Ext_H)) : Bool)
              then (pure 1#1)
              else (pure 0#1))))
          (← (do
            if ((← (currentlyEnabled Ext_H)) : Bool)
            then (pure 1#1)
            else (pure 0#1))))
        (← (do
          if ((← (currentlyEnabled Ext_H)) : Bool)
          then (pure 1#1)
          else (pure 0#1))))
      (← (do
        if ((not (← (currentlyEnabled Ext_H))) : Bool)
        then (pure 0#1)
        else (pure 1#1)))))

def update_mideleg_for_misa (_ : Unit) : SailM Unit := do
  writeReg mideleg (← (legalize_mideleg (← readReg mideleg) (← readReg mideleg)))
  let csr_reg ← do (csr_name_map_backwards "mideleg")
  if ((← (is_CSR_accessible csr_reg Machine CSRWrite)) : Bool)
  then (pure (csr_write_callback csr_reg (← readReg mideleg)))
  else (pure ())

def _get_Minterrupts_MEI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_Minterrupts_MSI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_Minterrupts_MTI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_Minterrupts_SGEI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _get_Minterrupts_VSEI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_Minterrupts_VSSI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_Minterrupts_VSTI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _update_Minterrupts_MEI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_Minterrupts_MSI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_Minterrupts_MTI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def supported_interrupts_mask (i : (BitVec 64)) : SailM (BitVec 64) := do
  (pure (Mk_Minterrupts
      ((_update_Minterrupts_LCOFI
          (_update_Minterrupts_SGEI
            (_update_Minterrupts_STI
              (_update_Minterrupts_SSI
                (_update_Minterrupts_SEI
                  (_update_Minterrupts_MTI
                    (_update_Minterrupts_MSI
                      (_update_Minterrupts_MEI (Mk_Minterrupts (ones (n := 64)))
                        (bool_to_bit plat_has_mei)) (bool_to_bit plat_has_msi))
                    (bool_to_bit plat_has_mti)) (bool_to_bit plat_has_sei))
                (bool_to_bit plat_has_ssi)) (bool_to_bit plat_has_sti)) (bool_to_bit (geilen >b 0)))
          (← (do
            if ((← (currentlyEnabled Ext_Sscofpmf)) : Bool)
            then (pure 1#1)
            else (pure 0#1)))) &&& i)))

def legalize_mie (o : (BitVec 64)) (v : (BitVec 64)) : SailM (BitVec 64) := do
  let v := (Mk_Minterrupts v)
  (supported_interrupts_mask
    (_update_Minterrupts_VSSI
      (_update_Minterrupts_VSTI
        (_update_Minterrupts_VSEI
          (_update_Minterrupts_SGEI
            (_update_Minterrupts_SSI
              (_update_Minterrupts_STI
                (_update_Minterrupts_SEI
                  (_update_Minterrupts_MSI
                    (_update_Minterrupts_MTI
                      (_update_Minterrupts_MEI
                        (_update_Minterrupts_LCOFI o
                          (← (do
                            if ((← (currentlyEnabled Ext_Sscofpmf)) : Bool)
                            then (pure (_get_Minterrupts_LCOFI v))
                            else (pure 0#1)))) (_get_Minterrupts_MEI v)) (_get_Minterrupts_MTI v))
                    (_get_Minterrupts_MSI v))
                  (← (do
                    if ((← (currentlyEnabled Ext_S)) : Bool)
                    then (pure (_get_Minterrupts_SEI v))
                    else (pure 0#1))))
                (← (do
                  if ((← (currentlyEnabled Ext_S)) : Bool)
                  then (pure (_get_Minterrupts_STI v))
                  else (pure 0#1))))
              (← (do
                if ((← (currentlyEnabled Ext_S)) : Bool)
                then (pure (_get_Minterrupts_SSI v))
                else (pure 0#1))))
            (← (do
              if ((← (currentlyEnabled Ext_H)) : Bool)
              then (pure (_get_Minterrupts_SGEI v))
              else (pure 0#1))))
          (← (do
            if ((← (currentlyEnabled Ext_H)) : Bool)
            then (pure (_get_Minterrupts_VSEI v))
            else (pure 0#1))))
        (← (do
          if ((← (currentlyEnabled Ext_H)) : Bool)
          then (pure (_get_Minterrupts_VSTI v))
          else (pure 0#1))))
      (← (do
        if ((← (currentlyEnabled Ext_H)) : Bool)
        then (pure (_get_Minterrupts_VSSI v))
        else (pure 0#1)))))

def update_mie_for_misa (_ : Unit) : SailM Unit := do
  writeReg mie (← (legalize_mie (← readReg mie) (← readReg mie)))
  (pure (csr_write_callback (← (csr_name_map_backwards "mie")) (← readReg mie)))

def legalize_mip (o : (BitVec 64)) (v : (BitVec 64)) : SailM (BitVec 64) := do
  let v := (Mk_Minterrupts v)
  (supported_interrupts_mask
    (_update_Minterrupts_VSSI
      (_update_Minterrupts_VSTI
        (_update_Minterrupts_VSEI
          (_update_Minterrupts_SGEI
            (_update_Minterrupts_STI
              (_update_Minterrupts_SSI
                (_update_Minterrupts_SEI
                  (_update_Minterrupts_LCOFI o
                    (← (do
                      if ((← (currentlyEnabled Ext_Sscofpmf)) : Bool)
                      then (pure (_get_Minterrupts_LCOFI v))
                      else (pure 0#1))))
                  (← (do
                    if ((← (currentlyEnabled Ext_S)) : Bool)
                    then (pure (_get_Minterrupts_SEI v))
                    else (pure 0#1))))
                (← (do
                  if ((← (currentlyEnabled Ext_S)) : Bool)
                  then (pure (_get_Minterrupts_SSI v))
                  else (pure 0#1))))
              (← (do
                if ((← (currentlyEnabled Ext_S)) : Bool)
                then
                  (do
                    if ((←((currentlyEnabled Ext_Sstc) <&&> (do
                         (pure ((_get_MEnvcfg_STCE (← readReg menvcfg)) == 1#1))))) : Bool)
                    then (pure (_get_Minterrupts_STI o))
                    else (pure (_get_Minterrupts_STI v)))
                else (pure 0#1)))) 0#1)
          (← (do
            if ((← (currentlyEnabled Ext_H)) : Bool)
            then (pure (_get_Minterrupts_VSEI (← readReg hvip)))
            else (pure 0#1))))
        (← (do
          if ((← (currentlyEnabled Ext_H)) : Bool)
          then
            (do
              if ((←((currentlyEnabled Ext_Sstc) <&&> (do
                   (pure ((_get_HEnvcfg_STCE (← (read_henvcfg ()))) == 1#1))))) : Bool)
              then (pure (_get_Minterrupts_VSTI o))
              else (pure (_get_Minterrupts_VSTI (← readReg hvip))))
          else (pure 0#1))))
      (← (do
        if ((← (currentlyEnabled Ext_H)) : Bool)
        then (pure (_get_Minterrupts_VSSI v))
        else (pure 0#1)))))

def update_mip_for_misa (_ : Unit) : SailM Unit := do
  writeReg mip (← (legalize_mip (← readReg mip) (← readReg mip)))
  (pure (csr_write_callback (← (csr_name_map_backwards "mip")) (← readReg mip)))

def update_mseccfg_for_misa (_ : Unit) : SailM Unit := do
  writeReg mseccfg (← (legalize_mseccfg (← readReg mseccfg) (← readReg mseccfg)))
  let csr_reg ← do (csr_name_map_backwards "mseccfg")
  if ((← (is_CSR_accessible csr_reg Machine CSRWrite)) : Bool)
  then
    (pure (long_csr_write_callback csr_reg (← (csr_name_map_backwards "mseccfgh"))
        (← readReg mseccfg)))
  else (pure ())

def _get_Mstatus_GVA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)

def _get_Mstatus_MPP (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 12 11)

def _get_Mstatus_MPRV (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _get_Mstatus_MPV (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 39 39)

def _get_Mstatus_MXR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)

def _get_Mstatus_SIE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_Mstatus_SPELP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _get_Mstatus_SPIE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_Mstatus_SPP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _get_Mstatus_SUM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _get_Mstatus_TSR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _get_Mstatus_TW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)

def _update_Mstatus_GVA (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 38 38 x)

def _update_Mstatus_MPP (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 12 11 x)

def _update_Mstatus_MPRV (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)

def _update_Mstatus_MPV (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 39 x)

def _update_Mstatus_MXR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 19 x)

def _update_Mstatus_SIE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_Mstatus_SPELP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)

def _update_Mstatus_SPIE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_Mstatus_SPP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _update_Mstatus_SUM (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)

def _update_Mstatus_TSR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)

def _update_Mstatus_TVM (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 20 x)

def _update_Mstatus_TW (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)

def have_nominal_privLevel (priv : (BitVec 2)) : SailM Bool := do
  match (priv : BitVec 2) with
  | 0b00 => (currentlyEnabled Ext_U)
  | 0b01 => (currentlyEnabled Ext_S)
  | 0b10 => (pure false)
  | _ => (pure true)

def lowest_supported_privLevel (_ : Unit) : SailM Privilege := do
  if ((← (currentlyEnabled Ext_U)) : Bool)
  then (pure User)
  else (pure Machine)

def _get_Mstatus_SDT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _update_Mstatus_SDT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 24 24 x)

def read_mstatus (_ : Unit) : SailM (BitVec 64) := do
  (pure (_update_Mstatus_SDT (← readReg mstatus)
      (← (do
        if ((← (currentlyEnabled Ext_Ssdbltrp)) : Bool)
        then (pure (_get_Mstatus_SDT (← readReg mstatus)))
        else (pure 0#1)))))

def update_mstatus_for_misa (_ : Unit) : SailM Unit := do
  let mxl := (architecture_bits_forwards RV64)
  writeReg mstatus (_update_Mstatus_SIE
    (_update_Mstatus_SPIE
      (_update_Mstatus_SPP
        (_update_Mstatus_MPP
          (_update_Mstatus_MPRV
            (_update_Mstatus_SUM
              (_update_Mstatus_MXR
                (_update_Mstatus_TVM
                  (_update_Mstatus_TW
                    (_update_Mstatus_TSR
                      (_update_Mstatus_SPELP
                        (_update_Mstatus_UXL
                          (_update_Mstatus_SXL
                            (_update_Mstatus_GVA
                              (_update_Mstatus_MPV (← readReg mstatus)
                                (← (do
                                  if ((← (currentlyEnabled Ext_H)) : Bool)
                                  then (pure (_get_Mstatus_MPV (← readReg mstatus)))
                                  else (pure 0#1))))
                              (← (do
                                if ((← (currentlyEnabled Ext_H)) : Bool)
                                then (pure (_get_Mstatus_GVA (← readReg mstatus)))
                                else (pure 0#1))))
                            (← (do
                              if ((←((pure (xlen != 32)) <&&> (do
                                   (currentlyEnabled Ext_S)))) : Bool)
                              then (pure mxl)
                              else (pure (zeros (n := 2))))))
                          (← (do
                            if ((←((pure (xlen != 32)) <&&> (do
                                 (currentlyEnabled Ext_U)))) : Bool)
                            then (pure mxl)
                            else (pure (zeros (n := 2))))))
                        (← (do
                          if ((←((pure (hartSupports Ext_Zicfilp)) <&&> (do
                               (currentlyEnabled Ext_S)))) : Bool)
                          then (pure (_get_Mstatus_SPELP (← readReg mstatus)))
                          else (pure 0#1))))
                      (← (do
                        if ((← (currentlyEnabled Ext_S)) : Bool)
                        then (pure (_get_Mstatus_TSR (← readReg mstatus)))
                        else (pure 0#1))))
                    (← (do
                      if ((← (currentlyEnabled Ext_U)) : Bool)
                      then (pure (_get_Mstatus_TW (← readReg mstatus)))
                      else (pure 0#1))))
                  (← (do
                    if ((← (virtual_memory_supported ())) : Bool)
                    then (pure (_get_Mstatus_TVM (← readReg mstatus)))
                    else (pure 0#1))))
                (← (do
                  if ((← (virtual_memory_supported ())) : Bool)
                  then (pure (_get_Mstatus_MXR (← readReg mstatus)))
                  else (pure 0#1))))
              (← (do
                if ((← (virtual_memory_supported ())) : Bool)
                then (pure (_get_Mstatus_SUM (← readReg mstatus)))
                else (pure 0#1))))
            (← (do
              if ((← (currentlyEnabled Ext_U)) : Bool)
              then (pure (_get_Mstatus_MPRV (← readReg mstatus)))
              else (pure 0#1))))
          (← (do
            if ((← (have_nominal_privLevel (_get_Mstatus_MPP (← readReg mstatus)))) : Bool)
            then (pure (_get_Mstatus_MPP (← readReg mstatus)))
            else (pure (privLevel_to_bits (← (lowest_supported_privLevel ())))))))
        (← (do
          if ((← (currentlyEnabled Ext_S)) : Bool)
          then (pure (_get_Mstatus_SPP (← readReg mstatus)))
          else (pure 0#1))))
      (← (do
        if ((← (currentlyEnabled Ext_S)) : Bool)
        then (pure (_get_Mstatus_SPIE (← readReg mstatus)))
        else (pure 0#1))))
    (← (do
      if ((← (currentlyEnabled Ext_S)) : Bool)
      then (pure (_get_Mstatus_SIE (← readReg mstatus)))
      else (pure 0#1))))
  (pure (long_csr_write_callback (← (csr_name_map_backwards "mstatus"))
      (← (csr_name_map_backwards "mstatush")) (← (read_mstatus ()))))

def update_csrs_for_misa (_ : Unit) : SailM Unit := do
  (update_mstatus_for_misa ())
  (update_menvcfg_for_misa ())
  (update_mseccfg_for_misa ())
  (update_mideleg_for_misa ())
  (update_medeleg_for_misa ())
  (update_mie_for_misa ())
  (update_mip_for_misa ())

def legalize_nominal_privLevel (requested : (BitVec 2)) (previous : (BitVec 2)) : SailM (BitVec 2) := do
  if ((← (have_nominal_privLevel requested)) : Bool)
  then (pure requested)
  else
    (do
      match illegal_privilege_reserved_behavior with
      | .IllegalPriv_Lowest => (pure (privLevel_to_bits (← (lowest_supported_privLevel ()))))
      | .IllegalPriv_Ignore =>
        (do
          if ((← (have_nominal_privLevel previous)) : Bool)
          then (pure previous)
          else (pure (privLevel_to_bits (← (lowest_supported_privLevel ()))))))

def undefined_Mstatus (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _update_Mstatus_FS (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 14 13 x)

def _update_Sstatus_FS (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 14 13 x)

def _set_Mstatus_FS (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_FS r v)

def _get_Sstatus_FS (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 14 13)

def _set_Sstatus_FS (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_FS r v)

def _update_Hstatus_GVA (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _set_Mstatus_GVA (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_GVA r v)

def _get_Hstatus_GVA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _set_Hstatus_GVA (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_GVA r v)

def _get_Mstatus_MBE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)

def _update_Mstatus_MBE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 37 37 x)

def _set_Mstatus_MBE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MBE r v)

def _get_Mstatus_MDT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 42 42)

def _update_Mstatus_MDT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 42 42 x)

def _set_Mstatus_MDT (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MDT r v)

def _get_Mstatus_MIE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_Mstatus_MIE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _set_Mstatus_MIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MIE r v)

def _get_Mstatus_MPELP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 41 41)

def _update_Mstatus_MPELP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 41 41 x)

def _set_Mstatus_MPELP (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MPELP r v)

def _get_Mstatus_MPIE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_Mstatus_MPIE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_Mstatus_MPIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MPIE r v)

def _set_Mstatus_MPP (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MPP r v)

def _set_Mstatus_MPRV (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MPRV r v)

def _set_Mstatus_MPV (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MPV r v)

def _update_Sstatus_MXR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 19 x)

def _set_Mstatus_MXR (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_MXR r v)

def _get_Sstatus_MXR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)

def _set_Sstatus_MXR (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_MXR r v)

def _get_Mstatus_SBE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 36 36)

def _update_Mstatus_SBE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 36 36 x)

def _set_Mstatus_SBE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SBE r v)

def _get_Mstatus_SD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 1))

def _update_Mstatus_SD (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 1) x)

def _update_Sstatus_SD (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 1) x)

def _set_Mstatus_SD (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SD r v)

def _get_Sstatus_SD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 1))

def _set_Sstatus_SD (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_SD r v)

def _update_Sstatus_SDT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 24 24 x)

def _set_Mstatus_SDT (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SDT r v)

def _get_Sstatus_SDT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _set_Sstatus_SDT (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_SDT r v)

def _update_Sstatus_SIE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_Mstatus_SIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SIE r v)

def _get_Sstatus_SIE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _set_Sstatus_SIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_SIE r v)

def _update_Sstatus_SPELP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)

def _set_Mstatus_SPELP (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SPELP r v)

def _get_Sstatus_SPELP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _set_Sstatus_SPELP (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_SPELP r v)

def _update_Sstatus_SPIE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_Mstatus_SPIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SPIE r v)

def _get_Sstatus_SPIE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _set_Sstatus_SPIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_SPIE r v)

def _update_Sstatus_SPP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _set_Mstatus_SPP (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SPP r v)

def _get_Sstatus_SPP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _set_Sstatus_SPP (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_SPP r v)

def _update_Sstatus_SUM (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)

def _set_Mstatus_SUM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SUM r v)

def _get_Sstatus_SUM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _set_Sstatus_SUM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_SUM r v)

def _set_Mstatus_SXL (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_SXL r v)

def _set_Mstatus_TSR (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_TSR r v)

def _set_Mstatus_TVM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_TVM r v)

def _set_Mstatus_TW (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_TW r v)

def _update_Sstatus_UXL (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 33 32 x)

def _set_Mstatus_UXL (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_UXL r v)

def _get_Sstatus_UXL (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 33 32)

def _set_Sstatus_UXL (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_UXL r v)

def _update_Mstatus_VS (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 9 x)

def _update_Sstatus_VS (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 9 x)

def _set_Mstatus_VS (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_VS r v)

def _get_Sstatus_VS (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 10 9)

def _set_Sstatus_VS (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_VS r v)

def _get_Mstatus_XS (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 16 15)

def _update_Mstatus_XS (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 15 x)

def _update_Sstatus_XS (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 15 x)

def _set_Mstatus_XS (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mstatus_XS r v)

def _get_Sstatus_XS (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 16 15)

def _set_Sstatus_XS (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Sstatus_XS r v)

def legalize_mstatus (o : (BitVec 64)) (v : (BitVec 64)) : SailM (BitVec 64) := do
  let v := (Mk_Mstatus v)
  let o ← do
    (pure (_update_Mstatus_SIE
        (_update_Mstatus_MIE
          (_update_Mstatus_SPIE
            (_update_Mstatus_MPIE
              (_update_Mstatus_SPP
                (_update_Mstatus_MPP
                  (_update_Mstatus_VS
                    (_update_Mstatus_FS
                      (_update_Mstatus_XS
                        (_update_Mstatus_MPRV
                          (_update_Mstatus_SUM
                            (_update_Mstatus_MXR
                              (_update_Mstatus_TVM
                                (_update_Mstatus_TW
                                  (_update_Mstatus_TSR
                                    (_update_Mstatus_SPELP
                                      (_update_Mstatus_SDT
                                        (_update_Mstatus_GVA
                                          (_update_Mstatus_MPV
                                            (_update_Mstatus_MPELP
                                              (_update_Mstatus_MDT o
                                                (← (do
                                                  if ((← (currentlyEnabled Ext_Smdbltrp)) : Bool)
                                                  then (pure (_get_Mstatus_MDT v))
                                                  else (pure 0#1))))
                                              (if ((hartSupports Ext_Zicfilp) : Bool)
                                              then (_get_Mstatus_MPELP v)
                                              else 0#1))
                                            (← (do
                                              if ((← (currentlyEnabled Ext_H)) : Bool)
                                              then (pure (_get_Mstatus_MPV v))
                                              else (pure 0#1))))
                                          (← (do
                                            if ((← (currentlyEnabled Ext_H)) : Bool)
                                            then (pure (_get_Mstatus_GVA v))
                                            else (pure 0#1))))
                                        (← (do
                                          if ((← (currentlyEnabled Ext_Ssdbltrp)) : Bool)
                                          then (pure (_get_Mstatus_SDT v))
                                          else (pure 0#1))))
                                      (← (do
                                        if ((←((pure (hartSupports Ext_Zicfilp)) <&&> (do
                                             (currentlyEnabled Ext_S)))) : Bool)
                                        then (pure (_get_Mstatus_SPELP v))
                                        else (pure 0#1))))
                                    (← (do
                                      if ((← (currentlyEnabled Ext_S)) : Bool)
                                      then (pure (_get_Mstatus_TSR v))
                                      else (pure 0#1))))
                                  (← (do
                                    if ((← (currentlyEnabled Ext_U)) : Bool)
                                    then (pure (_get_Mstatus_TW v))
                                    else (pure 0#1))))
                                (← (do
                                  if ((← (virtual_memory_supported ())) : Bool)
                                  then (pure (_get_Mstatus_TVM v))
                                  else (pure 0#1))))
                              (← (do
                                if ((← (virtual_memory_supported ())) : Bool)
                                then (pure (_get_Mstatus_MXR v))
                                else (pure 0#1))))
                            (← (do
                              if ((← (virtual_memory_supported ())) : Bool)
                              then (pure (_get_Mstatus_SUM v))
                              else (pure 0#1))))
                          (← (do
                            if ((← (currentlyEnabled Ext_U)) : Bool)
                            then (pure (_get_Mstatus_MPRV v))
                            else (pure 0#1)))) (extStatus_map_forwards Off))
                      (legalize_extStatus plat_mstatus_legal_fs (_get_Mstatus_FS v)))
                    (legalize_extStatus plat_mstatus_legal_vs (_get_Mstatus_VS v)))
                  (← (legalize_nominal_privLevel (_get_Mstatus_MPP v) (_get_Mstatus_MPP o))))
                (← (do
                  if ((← (currentlyEnabled Ext_S)) : Bool)
                  then (pure (_get_Mstatus_SPP v))
                  else (pure 0#1)))) (_get_Mstatus_MPIE v))
            (← (do
              if ((← (currentlyEnabled Ext_S)) : Bool)
              then (pure (_get_Mstatus_SPIE v))
              else (pure 0#1))))
          (← (do
            if ((not ((← (currentlyEnabled Ext_Smdbltrp)) && ((_get_Mstatus_MDT v) == 1#1))) : Bool)
            then (pure (_get_Mstatus_MIE v))
            else (pure 0#1))))
        (← (do
          if ((←((pure (not
                 ((← (currentlyEnabled Ext_Ssdbltrp)) && ((_get_Mstatus_SDT v) == 1#1)))) <&&> (do
               (currentlyEnabled Ext_S)))) : Bool)
          then (pure (_get_Mstatus_SIE v))
          else (pure 0#1)))))
  let dirty :=
    (((extStatus_map_backwards (_get_Mstatus_FS o)) == Dirty) || (((extStatus_map_backwards
            (_get_Mstatus_XS o)) == Dirty) || ((extStatus_map_backwards (_get_Mstatus_VS o)) == Dirty)))
  (pure (_update_Mstatus_SD o (bool_to_bit dirty)))

def undefined_Hstatus (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_Hstatus_HU (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _update_Hstatus_HU (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _set_Hstatus_HU (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_HU r v)

def _get_Hstatus_HUKTE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _update_Hstatus_HUKTE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 24 24 x)

def _set_Hstatus_HUKTE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_HUKTE r v)

def _get_Hstatus_HUPMM (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 49 48)

def _update_Hstatus_HUPMM (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 49 48 x)

def _set_Hstatus_HUPMM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_HUPMM r v)

def _get_Hstatus_SPV (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_Hstatus_SPV (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_Hstatus_SPV (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_SPV r v)

def _get_Hstatus_SPVP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _update_Hstatus_SPVP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _set_Hstatus_SPVP (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_SPVP r v)

def _get_Hstatus_VGEIN (v : (BitVec 64)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 17 12)

def _update_Hstatus_VGEIN (v : (BitVec 64)) (x : (BitVec 6)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 12 x)

def _set_Hstatus_VGEIN (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 6)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_VGEIN r v)

def _get_Hstatus_VSBE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _update_Hstatus_VSBE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_Hstatus_VSBE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_VSBE r v)

def _set_Hstatus_VSXL (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_VSXL r v)

def _get_Hstatus_VTSR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _update_Hstatus_VTSR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)

def _set_Hstatus_VTSR (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_VTSR r v)

def _update_Hstatus_VTVM (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 20 x)

def _set_Hstatus_VTVM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_VTVM r v)

def _get_Hstatus_VTW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)

def _update_Hstatus_VTW (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)

def _set_Hstatus_VTW (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hstatus_VTW r v)

def legalize_hstatus (h : (BitVec 64)) (v : (BitVec 64)) : SailM (BitVec 64) := do
  let v := (Mk_Hstatus v)
  (pure (_update_Hstatus_GVA
      (_update_Hstatus_SPV
        (_update_Hstatus_SPVP
          (_update_Hstatus_HU
            (_update_Hstatus_VGEIN
              (_update_Hstatus_VTVM
                (_update_Hstatus_VTW
                  (_update_Hstatus_VTSR
                    (_update_Hstatus_HUKTE
                      (_update_Hstatus_HUPMM h
                        (← (do
                          if (((← (currentlyEnabled Ext_Ssnpm)) && (is_supported_pmm PM_SSNPM
                                 (pmm_mode_backwards (_get_Hstatus_HUPMM v)))) : Bool)
                          then (pure (_get_Hstatus_HUPMM v))
                          else (pure (_get_Hstatus_HUPMM h)))))
                      (← (do
                        if ((← (currentlyEnabled Ext_Svukte)) : Bool)
                        then (pure (_get_Hstatus_HUKTE v))
                        else (pure 0#1)))) (_get_Hstatus_VTSR v)) (_get_Hstatus_VTW v))
                (_get_Hstatus_VTVM v))
              (if (((BitVec.toNatInt (_get_Hstatus_VGEIN v)) ≤b geilen) : Bool)
              then (_get_Hstatus_VGEIN v)
              else (_get_Hstatus_VGEIN h))) (_get_Hstatus_HU v)) (_get_Hstatus_SPVP v))
        (_get_Hstatus_SPV v)) (_get_Hstatus_GVA v)))

def undefined_Seccfg (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _set_Seccfg_MLPE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Seccfg_MLPE r v)

def _set_Seccfg_PMM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Seccfg_PMM r v)

def _set_HEnvcfg_PMM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_PMM r v)

def _set_MEnvcfg_PMM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_PMM r v)

def _set_SEnvcfg_PMM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SEnvcfg_PMM r v)

def _set_Seccfg_SSEED (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Seccfg_SSEED r v)

def _set_Seccfg_USEED (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Seccfg_USEED r v)

def undefined_MEnvcfg (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _set_MEnvcfg_ADUE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_ADUE r v)

def _set_HEnvcfg_ADUE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_ADUE r v)

def _set_MEnvcfg_CBCFE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_CBCFE r v)

def _set_HEnvcfg_CBCFE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_CBCFE r v)

def _set_SEnvcfg_CBCFE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SEnvcfg_CBCFE r v)

def _set_MEnvcfg_CBIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_CBIE r v)

def _set_HEnvcfg_CBIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_CBIE r v)

def _set_SEnvcfg_CBIE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SEnvcfg_CBIE r v)

def _set_MEnvcfg_CBZE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_CBZE r v)

def _set_HEnvcfg_CBZE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_CBZE r v)

def _set_SEnvcfg_CBZE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SEnvcfg_CBZE r v)

def _set_MEnvcfg_CDE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_CDE r v)

def _set_MEnvcfg_DTE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_DTE r v)

def _set_HEnvcfg_DTE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_DTE r v)

def _set_MEnvcfg_FIOM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_FIOM r v)

def _set_HEnvcfg_FIOM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_FIOM r v)

def _set_SEnvcfg_FIOM (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SEnvcfg_FIOM r v)

def _set_MEnvcfg_LPE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_LPE r v)

def _set_HEnvcfg_LPE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_LPE r v)

def _set_SEnvcfg_LPE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SEnvcfg_LPE r v)

def _set_MEnvcfg_PBMTE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_PBMTE r v)

def _set_HEnvcfg_PBMTE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_PBMTE r v)

def _set_MEnvcfg_SSE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_SSE r v)

def _set_HEnvcfg_SSE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_SSE r v)

def _set_SEnvcfg_SSE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SEnvcfg_SSE r v)

def _set_MEnvcfg_STCE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_MEnvcfg_STCE r v)

def _set_HEnvcfg_STCE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_HEnvcfg_STCE r v)

def undefined_SEnvcfg (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _set_SEnvcfg_UKTE (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SEnvcfg_UKTE r v)

def undefined_HEnvcfg (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def is_fiom_active (_ : Unit) : SailM Bool := do
  match (← readReg cur_privilege) with
  | .Machine => (pure false)
  | .Supervisor => (pure ((_get_MEnvcfg_FIOM (← readReg menvcfg)) == 1#1))
  | .User =>
    (pure (((_get_MEnvcfg_FIOM (← readReg menvcfg)) ||| (_get_SEnvcfg_FIOM (← readReg senvcfg))) == 1#1))
  | .VirtualSupervisor =>
    (pure (((_get_MEnvcfg_FIOM (← readReg menvcfg)) ||| (_get_HEnvcfg_FIOM (← readReg henvcfg))) == 1#1))
  | .VirtualUser =>
    (pure (((_get_MEnvcfg_FIOM (← readReg menvcfg)) ||| ((_get_HEnvcfg_FIOM (← readReg henvcfg)) ||| (_get_SEnvcfg_FIOM
              (← readReg senvcfg)))) == 1#1))

def undefined_Mtvec (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_Mtvec (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_Mtvec_Base (v : (BitVec 64)) : (BitVec (64 - 2)) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 2)

def _update_Mtvec_Base (v : (BitVec 64)) (x : (BitVec (64 - 2))) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 2 x)

def _set_Mtvec_Base (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec (64 - 2))) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mtvec_Base r v)

def _get_Mtvec_Mode (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)

def _update_Mtvec_Mode (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 0 x)

def _update_Hgatp32_Mode (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 31 x)

def _update_Hgatp64_Mode (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 60 x)

def _update_Satp32_Mode (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 31 x)

def _update_Satp64_Mode (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 60 x)

def _set_Mtvec_Mode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mtvec_Mode r v)

def _get_Hgatp32_Mode (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_Hgatp64_Mode (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 63 60)

def _get_Satp32_Mode (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_Satp64_Mode (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 63 60)

def _set_Hgatp32_Mode (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hgatp32_Mode r v)

def _set_Hgatp64_Mode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hgatp64_Mode r v)

def _set_Satp32_Mode (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Satp32_Mode r v)

def _set_Satp64_Mode (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Satp64_Mode r v)

/-- Type quantifiers: vectored_alignment_exp : Nat, k_ex21464828_ : Bool, direct_alignment_exp : Nat, k_ex21464826_
  : Bool, 2 ≤ direct_alignment_exp ∧ direct_alignment_exp ≤ 24, 2 ≤ vectored_alignment_exp
  ∧ vectored_alignment_exp ≤ 24 -/
def legalize_tvec (o : (BitVec 64)) (v : (BitVec 64)) (direct_supported : Bool) (direct_alignment_exp : Nat) (vectored_supported : Bool) (vectored_alignment_exp : Nat) : SailM (BitVec 64) := do
  let v := (Mk_Mtvec v)
  let v ← (( do
    match (trapVectorMode_forwards (_get_Mtvec_Mode v)) with
    | .TV_Direct =>
      (if (direct_supported : Bool)
      then (pure v)
      else (pure (_update_Mtvec_Mode v (_get_Mtvec_Mode o))))
    | .TV_Vector =>
      (if (vectored_supported : Bool)
      then (pure v)
      else (pure (_update_Mtvec_Mode v (_get_Mtvec_Mode o))))
    | _ =>
      (do
        match xtvec_mode_reserved_behavior with
        | .Xtvec_Fatal =>
          (reserved_behavior
            (HAppend.hAppend "Tried to write a reserved value ("
              (HAppend.hAppend (Int.repr (BitVec.toNatInt (_get_Mtvec_Mode v)))
                ") to the MODE field of xtvec.")))
        | .Xtvec_Ignore => (pure (_update_Mtvec_Mode v (_get_Mtvec_Mode o)))) ) : SailM Mtvec )
  let base_alignment ← (( do
    match (trapVectorMode_forwards (_get_Mtvec_Mode v)) with
    | .TV_Direct => (pure direct_alignment_exp)
    | .TV_Vector => (pure vectored_alignment_exp)
    | .TV_Reserved => (internal_error "core/sys_regs.sail" 795 "Reserved mode in xtvec.") ) : SailM
    tvec_alignment )
  if ((base_alignment >b 2) : Bool)
  then
    (pure (_update_Mtvec_Base v
        (Sail.BitVec.updateSubrange (_get_Mtvec_Base v) (base_alignment -i 3) 0
          (zeros (n := ((base_alignment -i 3) -i (0 -i 1)))))))
  else (pure v)

def undefined_Mcause (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_Mcause (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_Mcause_Cause (v : (BitVec 64)) : (BitVec (64 - 1)) :=
  (Sail.BitVec.extractLsb v (64 -i 2) 0)

def _update_Mcause_Cause (v : (BitVec 64)) (x : (BitVec (64 - 1))) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 2) 0 x)

def _set_Mcause_Cause (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec (64 - 1))) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mcause_Cause r v)

def _get_Mcause_IsInterrupt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v (64 -i 1) (64 -i 1))

def _update_Mcause_IsInterrupt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) (64 -i 1) x)

def _set_Mcause_IsInterrupt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Mcause_IsInterrupt r v)

/-- Type quantifiers: k_ex21464830_ : Bool -/
def legalize_cause (o : (BitVec 64)) (v : (BitVec 64)) (is_scause : Bool) : SailM (BitVec 64) := SailME.run do
  let v := (Mk_Mcause v)
  let code := (_get_Mcause_Cause v)
  if ((is_scause && (((BitVec.toNatInt code) ≤b 31) : Bool)) : Bool)
  then (pure v)
  else
    (do
      let _ ← (( do
        if (((_get_Mcause_IsInterrupt v) == 1#1) : Bool)
        then
          (do
            let is_platform_interrupt :=
              ((code &&& (sign_extend (m := (64 -i 1)) 0xF0#8)) != (zeros (n := (64 -i 1))))
            if (is_platform_interrupt : Bool)
            then SailME.throw (o : (BitVec 64))
            else
              (do
                let intr ← do (interruptType_bits_backwards (Sail.BitVec.extractLsb code 5 0))
                if ((is_reserved_interrupt intr) : Bool)
                then SailME.throw (o : (BitVec 64))
                else
                (do
                if (((intr == I_COF) && (not (hartSupports Ext_Sscofpmf))) : Bool)
                then SailME.throw (o : (BitVec 64))
                else
                (do
                if (((is_hypervisor_interrupt intr) && (not (hartSupports Ext_H))) : Bool)
                then SailME.throw (o : (BitVec 64))
                else (pure ())))))
        else
        (do
        if (((code &&& (sign_extend (m := (64 -i 1)) 0xC0#8)) != (zeros (n := (64 -i 1)))) : Bool)
        then SailME.throw (o : (BitVec 64))
        else
          (do
            let code := (Sail.BitVec.extractLsb code 5 0)
            if ((not (← (exceptionType_bits_backwards_matches code))) : Bool)
            then SailME.throw (o : (BitVec 64))
            else
              (do
                let exc ← do (exceptionType_bits_backwards code)
                if ((is_reserved_or_custom_exception exc) : Bool)
                then SailME.throw (o : (BitVec 64))
                else
                (do
                if (((exc == (E_Double_Trap ())) && (not (hartSupports Ext_Ssdbltrp))) : Bool)
                then SailME.throw (o : (BitVec 64))
                else
                (do
                if (((exc == (E_Software_Check ())) && (not
                       ((hartSupports Ext_Zicfilp) || (hartSupports Ext_Zicfiss)))) : Bool)
                then SailME.throw (o : (BitVec 64))
                else
                (do
                if (((exc == (E_Hardware_Error ())) && (privileged_isa_version_lt priv_isa_version
                       Privileged_ISA_1_13)) : Bool)
                then SailME.throw (o : (BitVec 64))
                else
                (do
                if (((is_hypervisor_exception exc) && (not (hartSupports Ext_H))) : Bool)
                then SailME.throw (o : (BitVec 64))
                else (pure ())))))))) ) : SailME (BitVec 64) Unit )
      (pure v))

def tvec_addr (m : (BitVec 64)) (c : (BitVec 64)) : (Option (BitVec 64)) :=
  let base : xlenbits := ((_get_Mtvec_Base m) +++ 0b00#2)
  match (trapVectorMode_forwards (_get_Mtvec_Mode m)) with
  | .TV_Direct => (some base)
  | .TV_Vector =>
    (if (((_get_Mcause_IsInterrupt c) == 1#1) : Bool)
    then (some (base + ((zero_extend (m := 64) (_get_Mcause_Cause c)) <<< 2)))
    else (some base))
  | .TV_Reserved => none

def legalize_xepc (v : (BitVec 64)) : (BitVec 64) :=
  if ((hartSupports Ext_Zca) : Bool)
  then (BitVec.update v 0 0#1)
  else (Sail.BitVec.updateSubrange v 1 0 (zeros (n := (1 -i (0 -i 1)))))

def align_pc (addr : (BitVec 64)) : SailM (BitVec 64) := do
  if ((← (currentlyEnabled Ext_Zca)) : Bool)
  then (pure (BitVec.update addr 0 0#1))
  else (pure (Sail.BitVec.updateSubrange addr 1 0 (zeros (n := (1 -i (0 -i 1))))))

def mtval_is_readonly_zero (_ : Unit) : Bool :=
  (not
    (illegal_instruction_writes_xtval || (virtual_instruction_writes_xtval || (software_breakpoint_writes_xtval || (hardware_breakpoint_writes_xtval || (misaligned_load_writes_xtval || (load_access_fault_writes_xtval || (load_page_fault_writes_xtval || (load_guest_page_fault_writes_xtval || (misaligned_samo_writes_xtval || (samo_access_fault_writes_xtval || (samo_page_fault_writes_xtval || (samo_guest_page_fault_writes_xtval || (misaligned_fetch_writes_xtval || (fetch_access_fault_writes_xtval || (fetch_page_fault_writes_xtval || (fetch_guest_page_fault_writes_xtval || (hardware_error_exception_writes_xtval || (reserved_exceptions_write_xtval || ((hartSupports
                                            Ext_Zicfiss) || (hartSupports Ext_Zicfilp)))))))))))))))))))))

def undefined_Counteren (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_Counteren (v : (BitVec 32)) : (BitVec 32) :=
  v

def _get_Counteren_CY (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_Counteren_CY (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_Counterin_CY (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_Counteren_CY (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Counteren_CY r v)

def _get_Counterin_CY (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _set_Counterin_CY (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Counterin_CY r v)

def _get_Counteren_HPM (v : (BitVec 32)) : (BitVec 29) :=
  (Sail.BitVec.extractLsb v 31 3)

def _update_Counteren_HPM (v : (BitVec 32)) (x : (BitVec 29)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 3 x)

def _update_Counterin_HPM (v : (BitVec 32)) (x : (BitVec 29)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 3 x)

def _set_Counteren_HPM (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 29)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Counteren_HPM r v)

def _get_Counterin_HPM (v : (BitVec 32)) : (BitVec 29) :=
  (Sail.BitVec.extractLsb v 31 3)

def _set_Counterin_HPM (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 29)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Counterin_HPM r v)

def _get_Counteren_IR (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_Counteren_IR (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_Counterin_IR (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_Counteren_IR (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Counteren_IR r v)

def _get_Counterin_IR (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _set_Counterin_IR (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Counterin_IR r v)

def _update_Counteren_TM (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_Counteren_TM (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Counteren_TM r v)

def sys_scounteren_writable_bits : (BitVec 32) := 0b11111111111111111111111111111111#32

def legalize_scounteren (_c : (BitVec 32)) (v : (BitVec 64)) : (BitVec 32) :=
  (Mk_Counteren ((Sail.BitVec.extractLsb v 31 0) &&& sys_scounteren_writable_bits))

def sys_hcounteren_writable_bits : (BitVec 32) := 0b11111111111111111111111111111111#32

def legalize_hcounteren (_c : (BitVec 32)) (v : (BitVec 64)) : (BitVec 32) :=
  (Mk_Counteren ((Sail.BitVec.extractLsb v 31 0) &&& sys_hcounteren_writable_bits))

def sys_mcounteren_writable_bits : (BitVec 32) := 0b11111111111111111111111111111111#32

def legalize_mcounteren (_c : (BitVec 32)) (v : (BitVec 64)) : (BitVec 32) :=
  (Mk_Counteren ((Sail.BitVec.extractLsb v 31 0) &&& sys_mcounteren_writable_bits))

def undefined_Counterin (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_Counterin (v : (BitVec 32)) : (BitVec 32) :=
  v

def legalize_mcountinhibit (_c : (BitVec 32)) (v : (BitVec 64)) : (BitVec 32) :=
  (Mk_Counterin ((Sail.BitVec.extractLsb v 31 0) &&& plat_mcountinhibit_writable_bits))

def undefined_Sstatus (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_Sstatus (v : (BitVec 64)) : (BitVec 64) :=
  v

/-- Type quantifiers: k_ex21464856_ : Bool -/
def lower_mstatus (m : (BitVec 64)) (virt : Bool) : SailM (BitVec 64) := do
  let s := (Mk_Sstatus (zeros (n := 64)))
  (pure (_update_Sstatus_SIE
      (_update_Sstatus_SPIE
        (_update_Sstatus_SPP
          (_update_Sstatus_VS
            (_update_Sstatus_FS
              (_update_Sstatus_XS
                (_update_Sstatus_SUM
                  (_update_Sstatus_MXR
                    (_update_Sstatus_SPELP
                      (_update_Sstatus_SDT
                        (_update_Sstatus_UXL (_update_Sstatus_SD s (_get_Mstatus_SD m))
                          (_get_Mstatus_UXL m))
                        (← (do
                          if ((←((currentlyEnabled Ext_Ssdbltrp) <&&> (do
                               ((pure (not virt)) <||> (do
                                 (pure ((_get_HEnvcfg_DTE (← (read_henvcfg ()))) == 1#1))))))) : Bool)
                          then (pure (_get_Mstatus_SDT m))
                          else (pure 0#1)))) (_get_Mstatus_SPELP m)) (_get_Mstatus_MXR m))
                  (_get_Mstatus_SUM m)) (_get_Mstatus_XS m)) (_get_Mstatus_FS m))
            (_get_Mstatus_VS m)) (_get_Mstatus_SPP m)) (_get_Mstatus_SPIE m)) (_get_Mstatus_SIE m)))

def lift_sstatus (m : (BitVec 64)) (s : (BitVec 64)) : (BitVec 64) :=
  let dirty :=
    (((extStatus_map_backwards (_get_Sstatus_FS s)) == Dirty) || (((extStatus_map_backwards
            (_get_Sstatus_XS s)) == Dirty) || ((extStatus_map_backwards (_get_Sstatus_VS s)) == Dirty)))
  (_update_Mstatus_SIE
    (_update_Mstatus_SPIE
      (_update_Mstatus_SPP
        (_update_Mstatus_VS
          (_update_Mstatus_FS
            (_update_Mstatus_XS
              (_update_Mstatus_SUM
                (_update_Mstatus_MXR
                  (_update_Mstatus_SPELP
                    (_update_Mstatus_SDT
                      (_update_Mstatus_UXL (_update_Mstatus_SD m (bool_to_bit dirty))
                        (_get_Sstatus_UXL s)) (_get_Sstatus_SDT s)) (_get_Sstatus_SPELP s))
                  (_get_Sstatus_MXR s)) (_get_Sstatus_SUM s)) (_get_Sstatus_XS s))
            (_get_Sstatus_FS s)) (_get_Sstatus_VS s)) (_get_Sstatus_SPP s)) (_get_Sstatus_SPIE s))
    (_get_Sstatus_SIE s))

/-- Type quantifiers: k_ex21464857_ : Bool -/
def legalize_sstatus (m : (BitVec 64)) (v : (BitVec 64)) (virt : Bool) : SailM (BitVec 64) := do
  let s := (Mk_Sstatus (zero_extend (m := 64) v))
  let s ← do
    (pure (_update_Sstatus_SDT s
        (← (do
          if ((←((pure virt) <&&> (do
               (pure ((_get_HEnvcfg_DTE (← (read_henvcfg ()))) == 0#1))))) : Bool)
          then (pure 0#1)
          else (pure (_get_Sstatus_SDT s))))))
  (legalize_mstatus m (lift_sstatus m s))

def undefined_Hgatp64 (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_Hgatp64 (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_Hgatp64_PPN (v : (BitVec 64)) : (BitVec 44) :=
  (Sail.BitVec.extractLsb v 43 0)

def _update_Hgatp64_PPN (v : (BitVec 64)) (x : (BitVec 44)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 43 0 x)

def _update_Hgatp32_PPN (v : (BitVec 32)) (x : (BitVec 22)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 0 x)

def _update_Satp32_PPN (v : (BitVec 32)) (x : (BitVec 22)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 0 x)

def _update_Satp64_PPN (v : (BitVec 64)) (x : (BitVec 44)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 43 0 x)

def _set_Hgatp64_PPN (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 44)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hgatp64_PPN r v)

def _get_Hgatp32_PPN (v : (BitVec 32)) : (BitVec 22) :=
  (Sail.BitVec.extractLsb v 21 0)

def _get_Satp32_PPN (v : (BitVec 32)) : (BitVec 22) :=
  (Sail.BitVec.extractLsb v 21 0)

def _get_Satp64_PPN (v : (BitVec 64)) : (BitVec 44) :=
  (Sail.BitVec.extractLsb v 43 0)

def _set_Hgatp32_PPN (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 22)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hgatp32_PPN r v)

def _set_Satp32_PPN (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 22)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Satp32_PPN r v)

def _set_Satp64_PPN (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 44)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Satp64_PPN r v)

def _get_Hgatp64_VMID (v : (BitVec 64)) : (BitVec 14) :=
  (Sail.BitVec.extractLsb v 57 44)

def _update_Hgatp64_VMID (v : (BitVec 64)) (x : (BitVec 14)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 57 44 x)

def _update_Hgatp32_VMID (v : (BitVec 32)) (x : (BitVec 7)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 28 22 x)

def _set_Hgatp64_VMID (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 14)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hgatp64_VMID r v)

def _get_Hgatp32_VMID (v : (BitVec 32)) : (BitVec 7) :=
  (Sail.BitVec.extractLsb v 28 22)

def _set_Hgatp32_VMID (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 7)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Hgatp32_VMID r v)

def undefined_Hgatp32 (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_Hgatp32 (v : (BitVec 32)) : (BitVec 32) :=
  v

def legalize_hgatp (arch : Architecture) (prev_value : (BitVec 64)) (written_value : (BitVec 64)) : SailM (BitVec 64) := do
  let v := (Mk_Hgatp64 written_value)
  let h :=
    (Mk_Hgatp64
      ((_get_Hgatp64_Mode v) +++ (0b00#2 +++ ((_get_Hgatp64_VMID v) +++ ((Sail.BitVec.extractLsb
                (_get_Hgatp64_PPN v) 43 2) +++ 0b00#2)))))
  let h :=
    (_update_Hgatp64_PPN
      (_update_Hgatp64_VMID h
        (zero_extend (m := 14) (Sail.BitVec.extractLsb (_get_Hgatp64_VMID h) (vmidlen -i 1) 0)))
      (zero_extend (m := 44)
        (Sail.BitVec.extractLsb (_get_Hgatp64_PPN h)
          ((Min.min (physaddr_bits -i pagesize_bits) 44) -i 1) 0)))
  match (← (hgatpMode_of_bits arch (_get_Hgatp64_Mode h))) with
  | none => (pure (_update_Hgatp64_Mode h (_get_Hgatp64_Mode (Mk_Hgatp64 prev_value))))
  | .some mode =>
    (match mode with
    | .HBare => (pure h)
    | .Sv39x4 =>
      (if (sys_hgatp_sv39x4_supported : Bool)
      then (pure h)
      else (pure (_update_Hgatp64_Mode h (_get_Hgatp64_Mode (Mk_Hgatp64 prev_value)))))
    | .Sv48x4 =>
      (if (sys_hgatp_sv48x4_supported : Bool)
      then (pure h)
      else (pure (_update_Hgatp64_Mode h (_get_Hgatp64_Mode (Mk_Hgatp64 prev_value)))))
    | .Sv57x4 =>
      (if (sys_hgatp_sv57x4_supported : Bool)
      then (pure h)
      else (pure (_update_Hgatp64_Mode h (_get_Hgatp64_Mode (Mk_Hgatp64 prev_value)))))
    | _ => (pure (_update_Hgatp64_Mode h (_get_Hgatp64_Mode (Mk_Hgatp64 prev_value)))))

def undefined_Satp64 (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_Satp64 (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_Satp64_Asid (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 59 44)

def _update_Satp64_Asid (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 44 x)

def _update_Satp32_Asid (v : (BitVec 32)) (x : (BitVec 9)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 30 22 x)

def _set_Satp64_Asid (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Satp64_Asid r v)

def _get_Satp32_Asid (v : (BitVec 32)) : (BitVec 9) :=
  (Sail.BitVec.extractLsb v 30 22)

def _set_Satp32_Asid (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 9)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_Satp32_Asid r v)

def undefined_Satp32 (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_Satp32 (v : (BitVec 32)) : (BitVec 32) :=
  v

def get_asid (stage : TranslationStage) : SailM (BitVec (if ( 64 = 32  : Bool) then 9 else 16)) := do
  match stage with
  | .S_Stage => (pure (_get_Satp64_Asid (Mk_Satp64 (← readReg satp))))
  | .VS_Stage => (pure (_get_Satp64_Asid (Mk_Satp64 (← readReg vsatp))))
  | .G_Stage => (pure (zeros (n := 16)))

def get_vmid (stage : TranslationStage) : SailM (BitVec (if ( 64 = 32  : Bool) then 7 else 14)) := do
  if ((stage == S_Stage) : Bool)
  then (pure (zeros (n := 14)))
  else (pure (_get_Hgatp64_VMID (Mk_Hgatp64 (← readReg hgatp))))

/-- Type quantifiers: k_ex21464858_ : Bool -/
def legalize_satp (arch : Architecture) (is_vsatp : Bool) (prev_value : (BitVec 64)) (written_value : (BitVec 64)) : SailM (BitVec 64) := do
  let s := (Mk_Satp64 written_value)
  let s :=
    (_update_Satp64_Asid s
      (zero_extend (m := 16) (Sail.BitVec.extractLsb (_get_Satp64_Asid s) (asidlen -i 1) 0)))
  let s :=
    if (is_vsatp : Bool)
    then s
    else
      (_update_Satp64_PPN s
        (zero_extend (m := 44)
          (Sail.BitVec.extractLsb (_get_Satp64_PPN s)
            ((Min.min (physaddr_bits -i pagesize_bits) 44) -i 1) 0)))
  let sv39_supported ← do
    if (is_vsatp : Bool)
    then (pure sys_vsatp_sv39_supported)
    else (currentlyEnabled Ext_Sv39)
  let sv48_supported ← do
    if (is_vsatp : Bool)
    then (pure sys_vsatp_sv48_supported)
    else (currentlyEnabled Ext_Sv48)
  let sv57_supported ← do
    if (is_vsatp : Bool)
    then (pure sys_vsatp_sv57_supported)
    else (currentlyEnabled Ext_Sv57)
  match (← (satpMode_of_bits arch (_get_Satp64_Mode s))) with
  | none => (pure prev_value)
  | .some Sv_mode =>
    (do
      match Sv_mode with
      | .Bare =>
        (do
          if ((←((pure is_vsatp) <||> (do
               (currentlyEnabled Ext_Svbare)))) : Bool)
          then (pure s)
          else (pure prev_value))
      | .Sv39 =>
        (if (sv39_supported : Bool)
        then (pure s)
        else (pure prev_value))
      | .Sv48 =>
        (if (sv48_supported : Bool)
        then (pure s)
        else (pure prev_value))
      | .Sv57 =>
        (if (sv57_supported : Bool)
        then (pure s)
        else (pure prev_value))
      | _ => (pure prev_value))

def undefined_FeatureEnabledResult (_ : Unit) : SailM FeatureEnabledResult := do
  (internal_pick [FEATURE_ENABLED, FEATURE_ILLEGAL, FEATURE_VIRTUAL])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def FeatureEnabledResult_of_num (arg_ : Nat) : FeatureEnabledResult :=
  match arg_ with
  | 0 => FEATURE_ENABLED
  | 1 => FEATURE_ILLEGAL
  | _ => FEATURE_VIRTUAL

def num_of_FeatureEnabledResult (arg_ : FeatureEnabledResult) : Int :=
  match arg_ with
  | .FEATURE_ENABLED => 0
  | .FEATURE_ILLEGAL => 1
  | .FEATURE_VIRTUAL => 2

