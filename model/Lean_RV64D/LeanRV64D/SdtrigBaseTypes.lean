import LeanRV64D.Prelude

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

def undefined_Trig_Type (_ : Unit) : SailM Trig_Type := do
  (internal_pick
    [TT_none, TT_legacy, TT_mcontrol, TT_icount, TT_itrigger, TT_etrigger, TT_mcontrol6, TT_tmexttrigger, TT_custom, TT_disabled, TT_reserved])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 10 -/
def Trig_Type_of_num (arg_ : Nat) : Trig_Type :=
  match arg_ with
  | 0 => TT_none
  | 1 => TT_legacy
  | 2 => TT_mcontrol
  | 3 => TT_icount
  | 4 => TT_itrigger
  | 5 => TT_etrigger
  | 6 => TT_mcontrol6
  | 7 => TT_tmexttrigger
  | 8 => TT_custom
  | 9 => TT_disabled
  | _ => TT_reserved

def num_of_Trig_Type (arg_ : Trig_Type) : Int :=
  match arg_ with
  | .TT_none => 0
  | .TT_legacy => 1
  | .TT_mcontrol => 2
  | .TT_icount => 3
  | .TT_itrigger => 4
  | .TT_etrigger => 5
  | .TT_mcontrol6 => 6
  | .TT_tmexttrigger => 7
  | .TT_custom => 8
  | .TT_disabled => 9
  | .TT_reserved => 10

def trig_type_bits_forwards (arg_ : (BitVec 4)) : Trig_Type :=
  match (arg_ : BitVec 4) with
  | 0b0000 => TT_none
  | 0b0001 => TT_legacy
  | 0b0010 => TT_mcontrol
  | 0b0011 => TT_icount
  | 0b0100 => TT_itrigger
  | 0b0101 => TT_etrigger
  | 0b0110 => TT_mcontrol6
  | 0b0111 => TT_tmexttrigger
  | 0b1111 => TT_disabled
  | 0b1100 => TT_custom
  | 0b1101 => TT_custom
  | 0b1110 => TT_custom
  | 0b1000 => TT_reserved
  | 0b1001 => TT_reserved
  | 0b1010 => TT_reserved
  | _ => TT_reserved

def trig_type_bits_backwards (arg_ : Trig_Type) : SailM (BitVec 4) := do
  match arg_ with
  | .TT_none => (pure 0b0000#4)
  | .TT_legacy => (pure 0b0001#4)
  | .TT_mcontrol => (pure 0b0010#4)
  | .TT_icount => (pure 0b0011#4)
  | .TT_itrigger => (pure 0b0100#4)
  | .TT_etrigger => (pure 0b0101#4)
  | .TT_mcontrol6 => (pure 0b0110#4)
  | .TT_tmexttrigger => (pure 0b0111#4)
  | .TT_disabled => (pure 0b1111#4)
  | _ =>
    (do
      sail_assert false "Pattern match failure at unknown location"
      throw Error.Exit)

def trig_type_bits_forwards_matches (arg_ : (BitVec 4)) : Bool :=
  match (arg_ : BitVec 4) with
  | 0b0000 => true
  | 0b0001 => true
  | 0b0010 => true
  | 0b0011 => true
  | 0b0100 => true
  | 0b0101 => true
  | 0b0110 => true
  | 0b0111 => true
  | 0b1111 => true
  | 0b1100 => true
  | 0b1101 => true
  | 0b1110 => true
  | 0b1000 => true
  | 0b1001 => true
  | 0b1010 => true
  | 0b1011 => true
  | _ => false

def trig_type_bits_backwards_matches (arg_ : Trig_Type) : Bool :=
  match arg_ with
  | .TT_none => true
  | .TT_legacy => true
  | .TT_mcontrol => true
  | .TT_icount => true
  | .TT_itrigger => true
  | .TT_etrigger => true
  | .TT_mcontrol6 => true
  | .TT_tmexttrigger => true
  | .TT_disabled => true
  | _ => false

def trig_type_name_forwards (arg_ : Trig_Type) : String :=
  match arg_ with
  | .TT_none => "none"
  | .TT_legacy => "legacy"
  | .TT_mcontrol => "mcontrol"
  | .TT_icount => "icount"
  | .TT_itrigger => "itrigger"
  | .TT_etrigger => "etrigger"
  | .TT_mcontrol6 => "mcontrol6"
  | .TT_tmexttrigger => "tmexttrigger"
  | .TT_custom => "custom"
  | .TT_disabled => "disabled"
  | .TT_reserved => "reserved"

def trig_type_name_backwards (arg_ : String) : SailM Trig_Type := do
  match arg_ with
  | "none" => (pure TT_none)
  | "legacy" => (pure TT_legacy)
  | "mcontrol" => (pure TT_mcontrol)
  | "icount" => (pure TT_icount)
  | "itrigger" => (pure TT_itrigger)
  | "etrigger" => (pure TT_etrigger)
  | "mcontrol6" => (pure TT_mcontrol6)
  | "tmexttrigger" => (pure TT_tmexttrigger)
  | "custom" => (pure TT_custom)
  | "disabled" => (pure TT_disabled)
  | "reserved" => (pure TT_reserved)
  | _ =>
    (do
      sail_assert false "Pattern match failure at unknown location"
      throw Error.Exit)

def trig_type_name_forwards_matches (arg_ : Trig_Type) : Bool :=
  match arg_ with
  | .TT_none => true
  | .TT_legacy => true
  | .TT_mcontrol => true
  | .TT_icount => true
  | .TT_itrigger => true
  | .TT_etrigger => true
  | .TT_mcontrol6 => true
  | .TT_tmexttrigger => true
  | .TT_custom => true
  | .TT_disabled => true
  | .TT_reserved => true

def trig_type_name_backwards_matches (arg_ : String) : Bool :=
  match arg_ with
  | "none" => true
  | "legacy" => true
  | "mcontrol" => true
  | "icount" => true
  | "itrigger" => true
  | "etrigger" => true
  | "mcontrol6" => true
  | "tmexttrigger" => true
  | "custom" => true
  | "disabled" => true
  | "reserved" => true
  | _ => false

def is_legal_trigger_type (tt : (BitVec 4)) : Bool :=
  (trig_type_bits_forwards_matches tt)

def undefined_Trig_Action (_ : Unit) : SailM Trig_Action := do
  (internal_pick
    [TA_Breakpoint, TA_Enter_Debug, TA_Trace_On, TA_Trace_Off, TA_Trace_Notify, TA_Ext_Trigger_0, TA_Ext_Trigger_1])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 6 -/
def Trig_Action_of_num (arg_ : Nat) : Trig_Action :=
  match arg_ with
  | 0 => TA_Breakpoint
  | 1 => TA_Enter_Debug
  | 2 => TA_Trace_On
  | 3 => TA_Trace_Off
  | 4 => TA_Trace_Notify
  | 5 => TA_Ext_Trigger_0
  | _ => TA_Ext_Trigger_1

def num_of_Trig_Action (arg_ : Trig_Action) : Int :=
  match arg_ with
  | .TA_Breakpoint => 0
  | .TA_Enter_Debug => 1
  | .TA_Trace_On => 2
  | .TA_Trace_Off => 3
  | .TA_Trace_Notify => 4
  | .TA_Ext_Trigger_0 => 5
  | .TA_Ext_Trigger_1 => 6

def trig_action_forwards (arg_ : (BitVec 6)) : SailM Trig_Action := do
  match (arg_ : BitVec 6) with
  | 0b000000 => (pure TA_Breakpoint)
  | 0b000001 => (pure TA_Enter_Debug)
  | 0b000010 => (pure TA_Trace_On)
  | 0b000011 => (pure TA_Trace_Off)
  | 0b000100 => (pure TA_Trace_Notify)
  | 0b001000 => (pure TA_Ext_Trigger_0)
  | 0b001001 => (pure TA_Ext_Trigger_1)
  | _ =>
    (do
      sail_assert false "Pattern match failure at unknown location"
      throw Error.Exit)

def trig_action_backwards (arg_ : Trig_Action) : (BitVec 6) :=
  match arg_ with
  | .TA_Breakpoint => 0b000000#6
  | .TA_Enter_Debug => 0b000001#6
  | .TA_Trace_On => 0b000010#6
  | .TA_Trace_Off => 0b000011#6
  | .TA_Trace_Notify => 0b000100#6
  | .TA_Ext_Trigger_0 => 0b001000#6
  | .TA_Ext_Trigger_1 => 0b001001#6

def trig_action_forwards_matches (arg_ : (BitVec 6)) : Bool :=
  match (arg_ : BitVec 6) with
  | 0b000000 => true
  | 0b000001 => true
  | 0b000010 => true
  | 0b000011 => true
  | 0b000100 => true
  | 0b001000 => true
  | 0b001001 => true
  | _ => false

def trig_action_backwards_matches (arg_ : Trig_Action) : Bool :=
  match arg_ with
  | .TA_Breakpoint => true
  | .TA_Enter_Debug => true
  | .TA_Trace_On => true
  | .TA_Trace_Off => true
  | .TA_Trace_Notify => true
  | .TA_Ext_Trigger_0 => true
  | .TA_Ext_Trigger_1 => true

def trigger_action_name_forwards (arg_ : Trig_Action) : String :=
  match arg_ with
  | .TA_Breakpoint => "Breakpoint"
  | .TA_Enter_Debug => "Enter Debug"
  | .TA_Trace_On => "Trace On"
  | .TA_Trace_Off => "Trace Off"
  | .TA_Trace_Notify => "Trace Notify"
  | .TA_Ext_Trigger_0 => "External Trigger Output 0"
  | .TA_Ext_Trigger_1 => "External Trigger Output 1"

def trigger_action_name_backwards (arg_ : String) : SailM Trig_Action := do
  match arg_ with
  | "Breakpoint" => (pure TA_Breakpoint)
  | "Enter Debug" => (pure TA_Enter_Debug)
  | "Trace On" => (pure TA_Trace_On)
  | "Trace Off" => (pure TA_Trace_Off)
  | "Trace Notify" => (pure TA_Trace_Notify)
  | "External Trigger Output 0" => (pure TA_Ext_Trigger_0)
  | "External Trigger Output 1" => (pure TA_Ext_Trigger_1)
  | _ =>
    (do
      sail_assert false "Pattern match failure at unknown location"
      throw Error.Exit)

def trigger_action_name_forwards_matches (arg_ : Trig_Action) : Bool :=
  match arg_ with
  | .TA_Breakpoint => true
  | .TA_Enter_Debug => true
  | .TA_Trace_On => true
  | .TA_Trace_Off => true
  | .TA_Trace_Notify => true
  | .TA_Ext_Trigger_0 => true
  | .TA_Ext_Trigger_1 => true

def trigger_action_name_backwards_matches (arg_ : String) : Bool :=
  match arg_ with
  | "Breakpoint" => true
  | "Enter Debug" => true
  | "Trace On" => true
  | "Trace Off" => true
  | "Trace Notify" => true
  | "External Trigger Output 0" => true
  | "External Trigger Output 1" => true
  | _ => false

def is_supported_action (a : (BitVec 6)) : SailM Bool := do
  if ((not (trig_action_forwards_matches a)) : Bool)
  then (pure false)
  else
    (do
      let act ← do (trig_action_forwards a)
      (pure (act == TA_Breakpoint)))

def undefined_Hit (_ : Unit) : SailM Hit := do
  (internal_pick [Hit_false, Hit_before, Hit_after, Hit_imm_after])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def Hit_of_num (arg_ : Nat) : Hit :=
  match arg_ with
  | 0 => Hit_false
  | 1 => Hit_before
  | 2 => Hit_after
  | _ => Hit_imm_after

def num_of_Hit (arg_ : Hit) : Int :=
  match arg_ with
  | .Hit_false => 0
  | .Hit_before => 1
  | .Hit_after => 2
  | .Hit_imm_after => 3

def hit_bits_forwards (arg_ : (BitVec 2)) : Hit :=
  match (arg_ : BitVec 2) with
  | 0b00 => Hit_false
  | 0b01 => Hit_before
  | 0b10 => Hit_after
  | _ => Hit_imm_after

def hit_bits_backwards (arg_ : Hit) : (BitVec 2) :=
  match arg_ with
  | .Hit_false => 0b00#2
  | .Hit_before => 0b01#2
  | .Hit_after => 0b10#2
  | .Hit_imm_after => 0b11#2

def hit_bits_forwards_matches (arg_ : (BitVec 2)) : Bool :=
  match (arg_ : BitVec 2) with
  | 0b00 => true
  | 0b01 => true
  | 0b10 => true
  | 0b11 => true
  | _ => false

def hit_bits_backwards_matches (arg_ : Hit) : Bool :=
  match arg_ with
  | .Hit_false => true
  | .Hit_before => true
  | .Hit_after => true
  | .Hit_imm_after => true

def hit_name_forwards (arg_ : Hit) : String :=
  match arg_ with
  | .Hit_false => "not-hit"
  | .Hit_before => "hit-before"
  | .Hit_after => "hit-after"
  | .Hit_imm_after => "hit-imm-after"

def hit_name_backwards (arg_ : String) : SailM Hit := do
  match arg_ with
  | "not-hit" => (pure Hit_false)
  | "hit-before" => (pure Hit_before)
  | "hit-after" => (pure Hit_after)
  | "hit-imm-after" => (pure Hit_imm_after)
  | _ =>
    (do
      sail_assert false "Pattern match failure at unknown location"
      throw Error.Exit)

def hit_name_forwards_matches (arg_ : Hit) : Bool :=
  match arg_ with
  | .Hit_false => true
  | .Hit_before => true
  | .Hit_after => true
  | .Hit_imm_after => true

def hit_name_backwards_matches (arg_ : String) : Bool :=
  match arg_ with
  | "not-hit" => true
  | "hit-before" => true
  | "hit-after" => true
  | "hit-imm-after" => true
  | _ => false

def undefined_Compare_Selection (_ : Unit) : SailM Compare_Selection := do
  (internal_pick [Compare_Address, Compare_Data])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 1 -/
def Compare_Selection_of_num (arg_ : Nat) : Compare_Selection :=
  match arg_ with
  | 0 => Compare_Address
  | _ => Compare_Data

def num_of_Compare_Selection (arg_ : Compare_Selection) : Int :=
  match arg_ with
  | .Compare_Address => 0
  | .Compare_Data => 1

def compare_select_bits_forwards (arg_ : (BitVec 1)) : Compare_Selection :=
  match (arg_ : BitVec 1) with
  | 0 => Compare_Address
  | _ => Compare_Data

def compare_select_bits_backwards (arg_ : Compare_Selection) : (BitVec 1) :=
  match arg_ with
  | .Compare_Address => 0#1
  | .Compare_Data => 1#1

def compare_select_bits_forwards_matches (arg_ : (BitVec 1)) : Bool :=
  match (arg_ : BitVec 1) with
  | 0 => true
  | 1 => true
  | _ => false

def compare_select_bits_backwards_matches (arg_ : Compare_Selection) : Bool :=
  match arg_ with
  | .Compare_Address => true
  | .Compare_Data => true

def trig_match_size_forwards (arg_ : (BitVec 3)) : SailM Int := do
  match (arg_ : BitVec 3) with
  | 0b000 => (pure 0)
  | 0b001 => (pure 8)
  | 0b010 => (pure 16)
  | 0b011 => (pure 32)
  | 0b100 => (pure 48)
  | 0b101 => (pure 64)
  | 0b110 => (pure 128)
  | _ =>
    (do
      sail_assert false "Pattern match failure at unknown location"
      throw Error.Exit)

/-- Type quantifiers: arg_ : Nat, List.elem arg_ [0, 8, 16, 32, 48, 64, 128] -/
def trig_match_size_backwards (arg_ : Nat) : (BitVec 3) :=
  match arg_ with
  | 0 => 0b000#3
  | 8 => 0b001#3
  | 16 => 0b010#3
  | 32 => 0b011#3
  | 48 => 0b100#3
  | 64 => 0b101#3
  | _ => 0b110#3

def trig_match_size_forwards_matches (arg_ : (BitVec 3)) : Bool :=
  match (arg_ : BitVec 3) with
  | 0b000 => true
  | 0b001 => true
  | 0b010 => true
  | 0b011 => true
  | 0b100 => true
  | 0b101 => true
  | 0b110 => true
  | _ => false

/-- Type quantifiers: arg_ : Nat, List.elem arg_ [0, 8, 16, 32, 48, 64, 128] -/
def trig_match_size_backwards_matches (arg_ : Nat) : Bool :=
  match arg_ with
  | 0 => true
  | 8 => true
  | 16 => true
  | 32 => true
  | 48 => true
  | 64 => true
  | 128 => true
  | _ => false

def undefined_Trig_Match (_ : Unit) : SailM Trig_Match := do
  (internal_pick
    [TM_EQ, TM_NAPOT, TM_GE, TM_LT, TM_MASK_LO, TM_MASK_HI, TM_NEQ, TM_NOT_NAPOT, TM_NOT_MASK_LO, TM_NOT_MASK_HI])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 9 -/
def Trig_Match_of_num (arg_ : Nat) : Trig_Match :=
  match arg_ with
  | 0 => TM_EQ
  | 1 => TM_NAPOT
  | 2 => TM_GE
  | 3 => TM_LT
  | 4 => TM_MASK_LO
  | 5 => TM_MASK_HI
  | 6 => TM_NEQ
  | 7 => TM_NOT_NAPOT
  | 8 => TM_NOT_MASK_LO
  | _ => TM_NOT_MASK_HI

def num_of_Trig_Match (arg_ : Trig_Match) : Int :=
  match arg_ with
  | .TM_EQ => 0
  | .TM_NAPOT => 1
  | .TM_GE => 2
  | .TM_LT => 3
  | .TM_MASK_LO => 4
  | .TM_MASK_HI => 5
  | .TM_NEQ => 6
  | .TM_NOT_NAPOT => 7
  | .TM_NOT_MASK_LO => 8
  | .TM_NOT_MASK_HI => 9

def trig_match_val_forwards (arg_ : (BitVec 4)) : SailM Trig_Match := do
  match (arg_ : BitVec 4) with
  | 0b0000 => (pure TM_EQ)
  | 0b0001 => (pure TM_NAPOT)
  | 0b0010 => (pure TM_GE)
  | 0b0011 => (pure TM_LT)
  | 0b0100 => (pure TM_MASK_LO)
  | 0b0101 => (pure TM_MASK_HI)
  | 0b1000 => (pure TM_NEQ)
  | 0b1001 => (pure TM_NOT_NAPOT)
  | 0b1100 => (pure TM_NOT_MASK_LO)
  | 0b1101 => (pure TM_NOT_MASK_HI)
  | _ =>
    (do
      sail_assert false "Pattern match failure at unknown location"
      throw Error.Exit)

def trig_match_val_backwards (arg_ : Trig_Match) : (BitVec 4) :=
  match arg_ with
  | .TM_EQ => 0b0000#4
  | .TM_NAPOT => 0b0001#4
  | .TM_GE => 0b0010#4
  | .TM_LT => 0b0011#4
  | .TM_MASK_LO => 0b0100#4
  | .TM_MASK_HI => 0b0101#4
  | .TM_NEQ => 0b1000#4
  | .TM_NOT_NAPOT => 0b1001#4
  | .TM_NOT_MASK_LO => 0b1100#4
  | .TM_NOT_MASK_HI => 0b1101#4

def trig_match_val_forwards_matches (arg_ : (BitVec 4)) : Bool :=
  match (arg_ : BitVec 4) with
  | 0b0000 => true
  | 0b0001 => true
  | 0b0010 => true
  | 0b0011 => true
  | 0b0100 => true
  | 0b0101 => true
  | 0b1000 => true
  | 0b1001 => true
  | 0b1100 => true
  | 0b1101 => true
  | _ => false

def trig_match_val_backwards_matches (arg_ : Trig_Match) : Bool :=
  match arg_ with
  | .TM_EQ => true
  | .TM_NAPOT => true
  | .TM_GE => true
  | .TM_LT => true
  | .TM_MASK_LO => true
  | .TM_MASK_HI => true
  | .TM_NEQ => true
  | .TM_NOT_NAPOT => true
  | .TM_NOT_MASK_LO => true
  | .TM_NOT_MASK_HI => true

def is_legal_match_val (m : (BitVec 4)) : Bool :=
  (trig_match_val_forwards_matches m)

