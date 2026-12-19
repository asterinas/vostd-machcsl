import LeanRV64D.LeanRV64D
import LeanRV64D.Option
import LeanRV64D.Flow
import LeanRV64D.Arith
import LeanRV64D.Prelude
import LeanRV64D.Errors
import LeanRV64D.Xlen
import LeanRV64D.Arithmetic
import LeanRV64D.PlatformConfig
import LeanRV64D.Callbacks
import LeanRV64D.SysRegs
import LeanRV64D.SdtrigBaseTypes
import LeanRV64D.SdtrigTypeUtils
import LeanRV64D.SdtrigPriority
import LeanRV64D.SdtrigTypes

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

def prevent_reentrance (act : Trig_Action) (priv : Privilege) : SailM Bool := do
  if ((bne act TA_Breakpoint) : Bool)
  then (pure false)
  else
    (do
      match sdtrig_breakpoint_reentrancy with
      | .Use_tcontrol =>
        ((pure (priv == Machine)) <&&> (do
          (pure ((_get_TControl_mte (← readReg tcontrol)) == 0#1))))
      | .Use_interrupt_enables =>
        (do
          match priv with
          | .Machine => (pure ((_get_Mstatus_MIE (← readReg mstatus)) == 0#1))
          | .Supervisor =>
            ((pure ((_get_Medeleg_Breakpoint (← readReg medeleg)) == 1#1)) <&&> (do
              (pure ((_get_Mstatus_SIE (← readReg mstatus)) == 0#1))))
          | .VirtualSupervisor =>
            ((pure ((_get_Medeleg_Breakpoint (← readReg medeleg)) == 1#1)) <&&> (do
              ((pure ((_get_Medeleg_Breakpoint (← readReg hedeleg)) == 1#1)) <&&> (do
                (pure ((_get_Mstatus_SIE (← readReg vsstatus)) == 0#1))))))
          | .VirtualUser => (pure false)
          | .User => (pure false))
      | .No_reentrancy_support => (pure false))

def sselect_match (t : TExtra) (priv : Privilege) : SailM Bool := do
  let ctx ← do (pure (_get_SContext_data (← readReg scontext)))
  match (t.sselect : BitVec 2) with
  | 0b00 => (pure true)
  | 0b01 =>
    (pure ((((BitVec.access t.sbytemask 0) == 1#1) || ((Sail.BitVec.extractLsb ctx 7 0) == (Sail.BitVec.extractLsb
              t.svalue 7 0))) && ((((BitVec.access t.sbytemask 1) == 1#1) || ((Sail.BitVec.extractLsb
                ctx 15 8) == (Sail.BitVec.extractLsb t.svalue 15 8))) && (((xlen == 32) || (((BitVec.access
                    t.sbytemask 2) == 1#1) || ((Sail.BitVec.extractLsb ctx 23 16) == (Sail.BitVec.extractLsb
                    t.svalue 23 16)))) && ((xlen == 32) || (((BitVec.access t.sbytemask 3) == 1#1) || ((Sail.BitVec.extractLsb
                    ctx 31 24) == (Sail.BitVec.extractLsb t.svalue 31 24))))))))
  | 0b10 =>
    (pure ((← (get_asid
            (if ((privLevel_is_virtual priv) : Bool)
            then VS_Stage
            else S_Stage))) == (trunc (m := 16) t.svalue)))
  | _ => (pure true)

def mhselect_match (t : TExtra) : SailM Bool := do
  let ctx ← do (pure (_get_MContext_hcontext (← readReg mcontext)))
  let v := (t.mhvalue +++ (Sail.BitVec.extractLsb t.mhselect 2 2))
  match (t.mhselect : BitVec 3) with
  | 0b000 => (pure true)
  | 0b001 => (pure (ctx == v))
  | 0b010 => (pure ((← (get_vmid VS_Stage)) == (trunc (m := 14) v)))
  | 0b100 => (pure ((Sail.BitVec.extractLsb ctx 12 0) == t.mhvalue))
  | 0b101 => (pure (ctx == v))
  | 0b110 => (pure ((← (get_vmid VS_Stage)) == (trunc (m := 14) v)))
  | _ => (pure true)

def textra_match (t : TExtra) (priv : Privilege) : SailM Bool := do
  ((mhselect_match t) <&&> (do
    (sselect_match t priv)))

/-- Type quantifiers: k_ex21465140_ : Bool -/
def icount_match (t : ICount) (priv : Privilege) (reentrance : Bool) : SailM Bool := do
  ((pure (not ((t.action == TA_Breakpoint) && reentrance))) <&&> (do
    (pure ((← (textra_match t.textra priv)) && (match priv with
        | .Machine => t.modes.m
        | .Supervisor => t.modes.s
        | .User => t.modes.u
        | .VirtualSupervisor => t.modes.vs
        | .VirtualUser => t.modes.vu : Bool)))))

/-- Type quantifiers: k_ex21465141_ : Bool -/
def match_icount_triggers (priv : Privilege) (reentrance : Bool) : SailM Unit := do
  if ((not (← (currentlyEnabled Ext_Sdtrig))) : Bool)
  then (pure ())
  else
    (do
      let loop_i_lower := 0
      let loop_i_upper := (num_triggers -i 1)
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          match (GetElem?.getElem! (← readReg triggers) i) with
          | .T_icount t =>
            (do
              if ((←((pure t.active) <&&> (do
                   (icount_match t priv reentrance)))) : Bool)
              then
                (do
                  let set_pending ← (( do
                    match (← readReg written_trigger_index) with
                    | .some (idx, .TDATA1) => (pure ((idx != i) || t.cfg.self_write_sets_pending))
                    | .some (_, _) => (pure true)
                    | none => (pure true) ) : SailM Bool )
                  let new_t : ICount :=
                    match (BitVec.toNatInt t.count) with
                    | 0 => t
                    | 1 =>
                      { t with count := 
                                 if (t.cfg.count_is_hardwired_one : Bool)
                                 then t.count
                                 else (zeros (n := 14)),
                               pending := set_pending }
                    | _ => { t with count := (BitVec.subInt t.count 1) }
                  writeReg triggers (vectorUpdate (← readReg triggers) i (T_icount new_t))
                  let _ : Unit :=
                    if ((get_config_print_trigger ()) : Bool)
                    then
                      (print_endline
                        (HAppend.hAppend "Matched icount trigger at index #"
                          (HAppend.hAppend (Int.repr i)
                            (HAppend.hAppend " with action " (trigger_action_name_forwards t.action)))))
                    else ()
                  (pure (trigger_match_callback i)))
              else (pure ()))
          | _ => (pure ())
      (pure loop_vars))

def itrigger_match (t : ITrigger) (intr : InterruptType) (from_priv : Privilege) (to_priv : Privilege) : SailM Bool := do
  let priv_match ← (( do
    ((pure (not (← (prevent_reentrance t.action to_priv)))) <&&> (do
      (pure ((← (textra_match t.textra from_priv)) && (match from_priv with
          | .Machine => t.modes.m
          | .Supervisor => t.modes.s
          | .User => t.modes.u
          | .VirtualSupervisor => t.modes.vs
          | .VirtualUser => t.modes.vu : Bool))))) ) : SailM Bool )
  (pure (priv_match && ((t.tdata2 &&& (make_itrigger_flag intr)) != (zeros (n := 64)))))

def match_itrigger_triggers (intr : InterruptType) (from_priv : Privilege) (to_priv : Privilege) : SailM Unit := do
  if ((not (← (currentlyEnabled Ext_Sdtrig))) : Bool)
  then (pure ())
  else
    (do
      let loop_i_lower := 0
      let loop_i_upper := (num_triggers -i 1)
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          match (GetElem?.getElem! (← readReg triggers) i) with
          | .T_itrigger t =>
            (do
              if ((← (itrigger_match t intr from_priv to_priv)) : Bool)
              then
                (do
                  writeReg triggers (vectorUpdate (← readReg triggers) i
                    (T_itrigger { t with pending := true, hit := true }))
                  let _ : Unit :=
                    if ((get_config_print_trigger ()) : Bool)
                    then
                      (print_endline
                        (HAppend.hAppend "Interrupt "
                          (HAppend.hAppend (interruptType_to_str intr)
                            (HAppend.hAppend " matched itrigger at index #"
                              (HAppend.hAppend (Int.repr i)
                                (HAppend.hAppend " with action "
                                  (trigger_action_name_forwards t.action)))))))
                    else ()
                  (pure (trigger_match_callback i)))
              else (pure ()))
          | _ => (pure ())
      (pure loop_vars))

def etrigger_match (t : ETrigger) (e : ExceptionType) (from_priv : Privilege) (to_priv : Privilege) : SailM Bool := do
  let priv_match ← (( do
    ((pure (not (← (prevent_reentrance t.action to_priv)))) <&&> (do
      (pure ((← (textra_match t.textra from_priv)) && (match from_priv with
          | .Machine => t.modes.m
          | .Supervisor => t.modes.s
          | .User => t.modes.u
          | .VirtualSupervisor => t.modes.vs
          | .VirtualUser => t.modes.vu : Bool))))) ) : SailM Bool )
  (pure (priv_match && ((t.tdata2 &&& (make_etrigger_flag e)) != (zeros (n := 64)))))

def match_etrigger_triggers (exc : ExceptionType) (from_priv : Privilege) (to_priv : Privilege) : SailM Unit := do
  if ((not (← (currentlyEnabled Ext_Sdtrig))) : Bool)
  then (pure ())
  else
    (do
      let loop_i_lower := 0
      let loop_i_upper := (num_triggers -i 1)
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          match (GetElem?.getElem! (← readReg triggers) i) with
          | .T_etrigger t =>
            (do
              if ((← (etrigger_match t exc from_priv to_priv)) : Bool)
              then
                (do
                  writeReg triggers (vectorUpdate (← readReg triggers) i
                    (T_etrigger { t with pending := true, hit := true }))
                  let _ : Unit :=
                    if ((get_config_print_trigger ()) : Bool)
                    then
                      (print_endline
                        (HAppend.hAppend "Exception "
                          (HAppend.hAppend (exceptionType_to_str exc)
                            (HAppend.hAppend " matched etrigger at index #"
                              (HAppend.hAppend (Int.repr i)
                                (HAppend.hAppend " with action "
                                  (trigger_action_name_forwards t.action)))))))
                    else ()
                  (pure (trigger_match_callback i)))
              else (pure ()))
          | _ => (pure ())
      (pure loop_vars))

/-- Type quantifiers: t_size : Nat, width : Nat, 0 < width ∧ width ≤ max_mem_access, List.elem
  t_size [0, 8, 16, 32, 48, 64, 128] -/
def compare_access_size (t_size : Nat) (width : Nat) : Bool :=
  ((t_size == 0) || (t_size == (8 *i width)))

/-- Type quantifiers: maskmax : Nat, 1 ≤ maskmax ∧ maskmax ≤ (64 - 1) -/
def compare_value_napot (maskmax : Nat) (value : (BitVec 64)) (tdata2 : (BitVec 64)) : SailM Bool := do
  let lsz ← (( do
    match (least_significant_zero tdata2) with
    | none =>
      (internal_error "extensions/Sdtrig/sdtrig_control.sail" 192
        (HAppend.hAppend "Invalid tdata2 for NAPOT match: " (BitVec.toFormatted tdata2)))
    | .some i => (pure i) ) : SailM Nat )
  sail_assert (lsz <b maskmax) "extensions/Sdtrig/sdtrig_control.sail:196.22-196.23"
  let M := ((xlen -i 1) -i lsz)
  sail_assert (M >b 0) "extensions/Sdtrig/sdtrig_control.sail:198.14-198.15"
  (pure ((Sail.BitVec.extractLsb value (xlen -i 1) (xlen -i M)) == (Sail.BitVec.extractLsb tdata2
        (xlen -i 1) (xlen -i M))))

def undefined_mask_type (_ : Unit) : SailM mask_type := do
  (internal_pick [MASK_LO, MASK_HI])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 1 -/
def mask_type_of_num (arg_ : Nat) : mask_type :=
  match arg_ with
  | 0 => MASK_LO
  | _ => MASK_HI

def num_of_mask_type (arg_ : mask_type) : Int :=
  match arg_ with
  | .MASK_LO => 0
  | .MASK_HI => 1

def compare_value_mask (value : (BitVec 64)) (tdata2 : (BitVec 64)) (mask_type : mask_type) : Bool :=
  let test_val :=
    if ((mask_type == MASK_LO) : Bool)
    then (Sail.BitVec.extractLsb value ((Int.tdiv xlen 2) -i 1) 0)
    else (Sail.BitVec.extractLsb value (xlen -i 1) (Int.tdiv xlen 2))
  let mask := (Sail.BitVec.extractLsb tdata2 (xlen -i 1) (Int.tdiv xlen 2))
  let check_val := (Sail.BitVec.extractLsb tdata2 ((Int.tdiv xlen 2) -i 1) 0)
  ((test_val &&& mask) == check_val)

/-- Type quantifiers: maskmax : Nat, 1 ≤ maskmax ∧ maskmax ≤ (64 - 1) -/
def compare_value_xlen (t_match : Trig_Match) (maskmax : Nat) (value : (BitVec 64)) (tdata2 : (BitVec 64)) : SailM Bool := do
  match t_match with
  | .TM_EQ => (pure (value == tdata2))
  | .TM_NAPOT => (compare_value_napot maskmax value tdata2)
  | .TM_GE => (pure (zopz0zKzJ_u value tdata2))
  | .TM_LT => (pure (zopz0zI_u value tdata2))
  | .TM_MASK_LO => (pure (compare_value_mask value tdata2 MASK_LO))
  | .TM_MASK_HI => (pure (compare_value_mask value tdata2 MASK_HI))
  | .TM_NEQ => (pure (value != tdata2))
  | .TM_NOT_NAPOT => (pure (not (← (compare_value_napot maskmax value tdata2))))
  | .TM_NOT_MASK_LO => (pure (not (compare_value_mask value tdata2 MASK_LO)))
  | .TM_NOT_MASK_HI => (pure (not (compare_value_mask value tdata2 MASK_HI)))

def negate_match (t_match : Trig_Match) : Trig_Match :=
  match t_match with
  | .TM_EQ => TM_NEQ
  | .TM_NAPOT => TM_NOT_NAPOT
  | .TM_GE => TM_LT
  | .TM_LT => TM_GE
  | .TM_MASK_LO => TM_NOT_MASK_LO
  | .TM_MASK_HI => TM_NOT_MASK_HI
  | .TM_NEQ => TM_EQ
  | .TM_NOT_NAPOT => TM_NAPOT
  | .TM_NOT_MASK_LO => TM_MASK_LO
  | .TM_NOT_MASK_HI => TM_MASK_HI

def is_negative_match (t_match : Trig_Match) : Bool :=
  match t_match with
  | .TM_NEQ => true
  | .TM_NOT_NAPOT => true
  | .TM_NOT_MASK_LO => true
  | .TM_NOT_MASK_HI => true
  | _ => false

/-- Type quantifiers: k_ex21465146_ : Bool, maskmax : Nat, width : Nat, 0 < width ∧
  width ≤ max_mem_access, 1 ≤ maskmax ∧ maskmax ≤ (64 - 1) -/
def compare_address (t_match : Trig_Match) (maskmax : Nat) (match_all : Bool) (addr : (BitVec 64)) (width : Nat) (tdata2 : (BitVec 64)) : SailM (Option (BitVec 64)) := SailME.run do
  let span :=
    if (match_all : Bool)
    then (width -i 1)
    else 0
  let is_negative := (is_negative_match t_match)
  let t_match :=
    if (is_negative : Bool)
    then (negate_match t_match)
    else t_match
  let match_val : (Option xlenbits) := none
  let match_val ← (( do
    let loop_i_lower := 0
    let loop_i_upper := span
    let mut loop_vars := match_val
    for i in [loop_i_lower:loop_i_upper:1]i do
      let match_val := loop_vars
      loop_vars ← do
        let match_addr := (BitVec.addInt addr i)
        if ((← (compare_value_xlen t_match maskmax match_addr tdata2)) : Bool)
        then
          (do
            if ((not is_negative) : Bool)
            then SailME.throw ((some match_addr) : (Option (BitVec 64)))
            else (pure (some match_addr)))
        else (pure match_val)
    (pure loop_vars) ) : SailME (Option (BitVec 64)) (Option (BitVec 64)) )
  if ((not is_negative) : Bool)
  then (pure none)
  else
  (if ((is_none match_val) : Bool)
  then (pure (some addr))
  else (pure none))

/-- Type quantifiers: maskmax : Nat, t_size : Nat, width : Nat, width ≥ 0, (is_mem_width_wide
  width), List.elem t_size [0, 8, 16, 32, 48, 64, 128], 1 ≤ maskmax ∧ maskmax ≤ (64 - 1) -/
def compare_value (t_match : Trig_Match) (t_size : Nat) (maskmax : Nat) (value : (BitVec (8 * k_width))) (width : Nat) (tdata2 : (BitVec 64)) : SailM Bool := do
  if (((width ≤b xlen_bytes) && (compare_access_size t_size width)) : Bool)
  then (compare_value_xlen t_match maskmax (zero_extend (m := 64) value) tdata2)
  else (pure false)

def is_mcontrol6_enabled (t : MControl6) (priv : Privilege) : SailM Bool := do
  ((pure (not (← (prevent_reentrance t.action priv)))) <&&> (do
    (pure ((← (textra_match t.textra priv)) && (match priv with
        | .Machine => t.modes.m
        | .Supervisor => t.modes.s
        | .User => t.modes.u
        | .VirtualSupervisor => t.modes.vs
        | .VirtualUser => t.modes.vu : Bool)))))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def match_mcontrol6 (idx : Nat) (t : MControl6) (priv : Privilege) (payload : MemoryTriggerPayload) : SailM (Option ((BitVec 64) × MControl_Variant)) := do
  if ((not (← (is_mcontrol6_enabled t priv))) : Bool)
  then (pure none)
  else
    (do
      let chain_info : String :=
        if (t.chain : Bool)
        then "in-chain"
        else "chain-terminating"
      let match_all := t.cfg.address_select_matches_all_addresses
      let maskmax := t.cfg.maskmax6
      sail_assert ((0 <b maskmax) && (maskmax <b xlen)) "extensions/Sdtrig/sdtrig_control.sail:324.37-324.38"
      match payload with
      | .TriggerFetchAddr addr =>
        (do
          if ((←((pure t.execute) <&&> (do
               ((pure (t.select == Compare_Address)) <&&> (do
                 ((pure (t.size == 0)) <&&> (do
                   (compare_value_xlen t.t_match maskmax addr t.tdata2)))))))) : Bool)
          then
            (let _ : Unit :=
              if ((get_config_print_trigger ()) : Bool)
              then
                (print_endline
                  (HAppend.hAppend "Matched "
                    (HAppend.hAppend chain_info
                      (HAppend.hAppend " memory execute address trigger at index #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend " with action " (trigger_action_name_forwards t.action)))))))
              else ()
            let _ : Unit := (trigger_match_callback idx)
            (pure (some (addr, MControl_Fetch_Address))))
          else (pure none))
      | .TriggerFetchInstr (⟨k_width, (addr, inst, width)⟩) =>
        (do
          if ((←((pure t.execute) <&&> (do
               ((pure (t.select == Compare_Address)) <&&> (do
                 ((pure (compare_access_size t.size width)) <&&> (do
                   (compare_value_xlen t.t_match maskmax addr t.tdata2)))))))) : Bool)
          then
            (let _ : Unit :=
              if ((get_config_print_trigger ()) : Bool)
              then
                (print_endline
                  (HAppend.hAppend "Matched "
                    (HAppend.hAppend chain_info
                      (HAppend.hAppend " memory execute address trigger at index #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend " with action " (trigger_action_name_forwards t.action)))))))
              else ()
            let _ : Unit := (trigger_match_callback idx)
            (pure (some (addr, MControl_Fetch_Address))))
          else
          (do
          if ((←((pure t.execute) <&&> (do
               ((pure (t.select == Compare_Data)) <&&> (do
                 (compare_value t.t_match t.size maskmax inst width t.tdata2)))))) : Bool)
          then
            (let _ : Unit :=
              if ((get_config_print_trigger ()) : Bool)
              then
                (print_endline
                  (HAppend.hAppend "Matched "
                    (HAppend.hAppend chain_info
                      (HAppend.hAppend " memory execute data trigger at index #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend " with action " (trigger_action_name_forwards t.action)))))))
              else ()
            let _ : Unit := (trigger_match_callback idx)
            (pure (some (addr, MControl_Fetch_Data))))
          else (pure none)))
      | .TriggerAddress (addr_type, addr, width) =>
        (do
          let addr_type_match : Bool :=
            match addr_type with
            | .TriggerAddress_Load => t.load
            | .TriggerAddress_Store => t.store
            | .TriggerAddress_AMO => (t.store || t.load)
          let size_match : Bool := (compare_access_size t.size width)
          if ((addr_type_match && (size_match && (t.select == Compare_Address))) : Bool)
          then
            (do
              let compare_result ← do
                (compare_address t.t_match maskmax match_all addr width t.tdata2)
              match compare_result with
              | .some addr =>
                (let _ : Unit :=
                  if ((get_config_print_trigger ()) : Bool)
                  then
                    (print_endline
                      (HAppend.hAppend "Matched "
                        (HAppend.hAppend chain_info
                          (HAppend.hAppend " memory address trigger at index #"
                            (HAppend.hAppend (Int.repr idx)
                              (HAppend.hAppend " with action "
                                (trigger_action_name_forwards t.action)))))))
                  else ()
                let _ : Unit := (trigger_match_callback idx)
                (pure (some (addr, MControl_Data_Address))))
              | none => (pure none))
          else (pure none))
      | .TriggerStore (⟨k_width, (addr, data, width)⟩) =>
        (do
          if ((t.store && ((t.select == Compare_Address) && (compare_access_size t.size width))) : Bool)
          then
            (do
              let compare_result ← do
                (compare_address t.t_match maskmax match_all addr width t.tdata2)
              match compare_result with
              | .some addr =>
                (let _ : Unit :=
                  if ((get_config_print_trigger ()) : Bool)
                  then
                    (print_endline
                      (HAppend.hAppend "Matched "
                        (HAppend.hAppend chain_info
                          (HAppend.hAppend " memory store address trigger at index #"
                            (HAppend.hAppend (Int.repr idx)
                              (HAppend.hAppend " with action "
                                (trigger_action_name_forwards t.action)))))))
                  else ()
                let _ : Unit := (trigger_match_callback idx)
                (pure (some (addr, MControl_Data_Address))))
              | none => (pure none))
          else
          (do
          if ((←((pure t.store) <&&> (do
               ((pure (t.select == Compare_Data)) <&&> (do
                 (compare_value t.t_match t.size maskmax data width t.tdata2)))))) : Bool)
          then
            (let _ : Unit :=
              if ((get_config_print_trigger ()) : Bool)
              then
                (print_endline
                  (HAppend.hAppend "Matched "
                    (HAppend.hAppend chain_info
                      (HAppend.hAppend " memory store data trigger at index #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend " with action " (trigger_action_name_forwards t.action)))))))
              else ()
            let _ : Unit := (trigger_match_callback idx)
            (pure (some (addr, MControl_Store_Data))))
          else (pure none)))
      | .TriggerLoadData (⟨k_width, (addr, data, width)⟩) =>
        (do
          if ((←((pure t.load) <&&> (do
               ((pure (t.select == Compare_Data)) <&&> (do
                 (compare_value t.t_match t.size maskmax data width t.tdata2)))))) : Bool)
          then
            (let _ : Unit :=
              if ((get_config_print_trigger ()) : Bool)
              then
                (print_endline
                  (HAppend.hAppend "Matched "
                    (HAppend.hAppend chain_info
                      (HAppend.hAppend " memory load data trigger at index #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend " with action " (trigger_action_name_forwards t.action)))))))
              else ()
            let _ : Unit := (trigger_match_callback idx)
            (pure (some (addr, MControl_Load_Data))))
          else (pure none))
      | .TriggerAMOData (⟨k_width, (addr, loaded, stored, width)⟩) =>
        (do
          if ((not ((t.load || t.store) && (t.select == Compare_Data))) : Bool)
          then (pure none)
          else
            (do
              let load_matched ← do
                ((pure t.load) <&&> (do
                  (compare_value t.t_match t.size maskmax loaded width t.tdata2)))
              let store_matched ← do
                ((pure t.store) <&&> (do
                  (compare_value t.t_match t.size maskmax stored width t.tdata2)))
              if ((load_matched || store_matched) : Bool)
              then
                (let _ : Unit :=
                  if ((get_config_print_trigger ()) : Bool)
                  then
                    (print_endline
                      (HAppend.hAppend "Matched "
                        (HAppend.hAppend chain_info
                          (HAppend.hAppend " memory data trigger at index #"
                            (HAppend.hAppend (Int.repr idx)
                              (HAppend.hAppend " with action "
                                (trigger_action_name_forwards t.action)))))))
                  else ()
                let _ : Unit := (trigger_match_callback idx)
                (pure (some (addr, MControl_Load_Data))))
              else (pure none))))

def undefined_loop_chain_state (_ : Unit) : SailM loop_chain_state := do
  (internal_pick [NotInChain, InChainWithMatch, InChainWithoutMatch])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def loop_chain_state_of_num (arg_ : Nat) : loop_chain_state :=
  match arg_ with
  | 0 => NotInChain
  | 1 => InChainWithMatch
  | _ => InChainWithoutMatch

def num_of_loop_chain_state (arg_ : loop_chain_state) : Int :=
  match arg_ with
  | .NotInChain => 0
  | .InChainWithMatch => 1
  | .InChainWithoutMatch => 2

def loop_chain_state_name_forwards_matches (arg_ : loop_chain_state) : Bool :=
  match arg_ with
  | .NotInChain => true
  | .InChainWithMatch => true
  | .InChainWithoutMatch => true

def loop_chain_state_name_backwards_matches (arg_ : String) : Bool :=
  match arg_ with
  | "not-in-chain" => true
  | "in-chain-with-match" => true
  | "in-chain-without-match" => true
  | _ => false

/-- Type quantifiers: k_ex21465155_ : Bool -/
def match_memory_triggers (priv : Privilege) (payload : MemoryTriggerPayload) (hit : Hit) (is_gva : Bool) : SailM (Option (Trig_Action × Nat × (BitVec 64) × Bool)) := do
  sail_assert (num_triggers >b 0) "extensions/Sdtrig/sdtrig_control.sail:449.25-449.26"
  sail_assert ((hit == Hit_before) || (hit == Hit_imm_after)) "extensions/Sdtrig/sdtrig_control.sail:455.49-455.50"
  let chain_state ← (( do
    if ((trigger_is_in_chain (GetElem?.getElem! (← readReg triggers) 0)) : Bool)
    then (pure InChainWithMatch)
    else (pure NotInChain) ) : SailM loop_chain_state )
  let chain_priority : LeanRV64D.trigger_priority := max_trigger_priority
  let matched_info : (Option pending_trigger_info) := none
  let matched_prio : LeanRV64D.trigger_priority := min_trigger_priority
  let (chain_priority, chain_state, matched_info, matched_prio) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (num_triggers -i 1)
    let mut loop_vars := (chain_priority, chain_state, matched_info, matched_prio)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (chain_priority, chain_state, matched_info, matched_prio) := loop_vars
      loop_vars ← do
        let (chain_priority, chain_state, matched_info, matched_prio) ← (( do
          match (GetElem?.getElem! (← readReg triggers) i) with
          | .T_mcontrol6 t =>
            (do
              let (match_result, chain_priority) ← (( do
                match t.match_info with
                | none =>
                  (do
                    let (a__2281, chain_priority) ← (( do
                      if ((bne chain_state InChainWithoutMatch) : Bool)
                      then
                        (do
                          let (a__2282, chain_priority) ← (( do
                            match (← (match_mcontrol6 i t priv payload)) with
                            | none => (pure (none, chain_priority))
                            | .some (tval, mvariant) =>
                              (let chain_priority : LeanRV64D.trigger_priority :=
                                (Min.min chain_priority (mcontrol_priority mvariant))
                              (pure ((some
                                  { tval := tval
                                    is_gva := is_gva
                                    hit := hit
                                    mvariant := mvariant
                                    chain_priority := chain_priority
                                    priv := priv }), chain_priority))) ) : SailM
                            ((Option mcontrol_match_info) × Nat) )
                          (pure (a__2282, chain_priority)))
                      else (pure (none, chain_priority)) ) : SailM
                      ((Option mcontrol_match_info) × Nat) )
                    (pure (a__2281, chain_priority)))
                | .some { chain_priority := trig_priority, tval := _, priv := _, mvariant := _, is_gva := _, hit := _ } =>
                  (do
                    sail_assert ((chain_state == NotInChain) || (chain_state == InChainWithMatch)) "extensions/Sdtrig/sdtrig_control.sail:489.78-489.79"
                    sail_assert (trig_priority ≤b chain_priority) "extensions/Sdtrig/sdtrig_control.sail:491.50-491.51"
                    let chain_priority : LeanRV64D.trigger_priority := trig_priority
                    (pure (t.match_info, chain_priority))) ) : SailM
                ((Option mcontrol_match_info) × Nat) )
              writeReg triggers (vectorUpdate (← readReg triggers) i
                (T_mcontrol6 { t with match_info := match_result }))
              let (chain_priority, chain_state, matched_info, matched_prio) ← (( do
                match chain_state with
                | .NotInChain =>
                  (do
                    let (chain_priority, chain_state, matched_info, matched_prio) ← (( do
                      if (t.chain : Bool)
                      then
                        (let chain_state : loop_chain_state :=
                          if ((is_some match_result) : Bool)
                          then InChainWithMatch
                          else InChainWithoutMatch
                        (pure (chain_priority, chain_state, matched_info, matched_prio)))
                      else
                        (do
                          let (matched_info, matched_prio) ← (( do
                            if ((← (is_mcontrol6_enabled t priv)) : Bool)
                            then
                              (let (matched_info, matched_prio) : ((Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat) :=
                                match match_result with
                                | none => (matched_info, matched_prio)
                                | .some { tval := tval, is_gva := is_gva, hit := h, chain_priority := prio, priv := match_priv, mvariant := _ } =>
                                  (let (matched_info, matched_prio) : ((Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat) :=
                                    if (((h == hit) && ((match_priv == priv) && ((is_none
                                               matched_info) || ((prio >b matched_prio) : Bool)))) : Bool)
                                    then
                                      (let matched_info : (Option pending_trigger_info) :=
                                        (some (t.action, i, tval, is_gva))
                                      let matched_prio : LeanRV64D.trigger_priority := prio
                                      (matched_info, matched_prio))
                                    else (matched_info, matched_prio)
                                  (matched_info, matched_prio))
                              (pure (matched_info, matched_prio)))
                            else (pure (matched_info, matched_prio)) ) : SailM
                            ((Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat) )
                          let chain_priority : LeanRV64D.trigger_priority := max_trigger_priority
                          (pure (chain_priority, chain_state, matched_info, matched_prio))) ) :
                      SailM
                      (Nat × loop_chain_state × (Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat)
                      )
                    (pure (chain_priority, chain_state, matched_info, matched_prio)))
                | .InChainWithoutMatch =>
                  (do
                    sail_assert (is_none match_result) "extensions/Sdtrig/sdtrig_control.sail:527.40-527.41"
                    let (chain_priority, chain_state) : (Nat × loop_chain_state) :=
                      if ((not t.chain) : Bool)
                      then
                        (let chain_state : loop_chain_state := NotInChain
                        let chain_priority : LeanRV64D.trigger_priority := max_trigger_priority
                        (chain_priority, chain_state))
                      else (chain_priority, chain_state)
                    (pure (chain_priority, chain_state, matched_info, matched_prio)))
                | .InChainWithMatch =>
                  (do
                    let (chain_priority, chain_state, matched_info, matched_prio) ← (( do
                      if (t.chain : Bool)
                      then
                        (let chain_state : loop_chain_state :=
                          if ((is_none match_result) : Bool)
                          then InChainWithoutMatch
                          else chain_state
                        (pure (chain_priority, chain_state, matched_info, matched_prio)))
                      else
                        (do
                          let chain_state : loop_chain_state := NotInChain
                          let chain_priority : LeanRV64D.trigger_priority := max_trigger_priority
                          let (matched_info, matched_prio) ← (( do
                            if ((← (is_mcontrol6_enabled t priv)) : Bool)
                            then
                              (let (matched_info, matched_prio) : ((Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat) :=
                                match match_result with
                                | none => (matched_info, matched_prio)
                                | .some { tval := tval, is_gva := is_gva, hit := h, chain_priority := prio, priv := match_priv, mvariant := _ } =>
                                  (let (matched_info, matched_prio) : ((Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat) :=
                                    if (((h == hit) && ((match_priv == priv) && ((is_none
                                               matched_info) || ((prio >b matched_prio) : Bool)))) : Bool)
                                    then
                                      (let matched_info : (Option pending_trigger_info) :=
                                        (some (t.action, i, tval, is_gva))
                                      let matched_prio : LeanRV64D.trigger_priority := prio
                                      (matched_info, matched_prio))
                                    else (matched_info, matched_prio)
                                  (matched_info, matched_prio))
                              (pure (matched_info, matched_prio)))
                            else (pure (matched_info, matched_prio)) ) : SailM
                            ((Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat) )
                          (pure (chain_priority, chain_state, matched_info, matched_prio))) ) :
                      SailM
                      (Nat × loop_chain_state × (Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat)
                      )
                    (pure (chain_priority, chain_state, matched_info, matched_prio))) ) : SailM
                (Nat × loop_chain_state × (Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat)
                )
              (pure (chain_priority, chain_state, matched_info, matched_prio)))
          | _ =>
            (let chain_state : loop_chain_state := NotInChain
            let chain_priority : LeanRV64D.trigger_priority := max_trigger_priority
            (pure (chain_priority, chain_state, matched_info, matched_prio))) ) : SailM
          (Nat × loop_chain_state × (Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat) )
        (pure (chain_priority, chain_state, matched_info, matched_prio))
    (pure loop_vars) ) : SailM
    (Nat × loop_chain_state × (Option (Trig_Action × Nat × (BitVec 64) × Bool)) × Nat) )
  (pure matched_info)

def clear_mcontrol6_matches (_ : Unit) : SailM Unit := do
  if ((not (← (currentlyEnabled Ext_Sdtrig))) : Bool)
  then (pure ())
  else
    (do
      let loop_i_lower := 0
      let loop_i_upper := (num_triggers -i 1)
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          match (GetElem?.getElem! (← readReg triggers) i) with
          | .T_mcontrol6 s =>
            writeReg triggers (vectorUpdate (← readReg triggers) i
              (T_mcontrol6 { s with match_info := none }))
          | _ => (pure ())
      (pure loop_vars))

/-- Type quantifiers: k_ex21465156_ : Bool -/
def match_memory_trigger_before (priv : Privilege) (payload : MemoryTriggerPayload) (is_gva : Bool) : SailM (Option (Trig_Action × Nat × (BitVec 64) × Bool)) := do
  if ((not (← (currentlyEnabled Ext_Sdtrig))) : Bool)
  then (pure none)
  else (match_memory_triggers priv payload Hit_before is_gva)

/-- Type quantifiers: k_ex21465157_ : Bool -/
def match_memory_trigger_after (priv : Privilege) (payload : MemoryTriggerPayload) (is_gva : Bool) : SailM Unit := do
  if ((not (← (currentlyEnabled Ext_Sdtrig))) : Bool)
  then (pure ())
  else
    (do
      let _ ← do (match_memory_triggers priv payload Hit_imm_after is_gva)
      (pure ()))

def fire_pending_before_triggers (_pti : (Trig_Action × Nat × (BitVec 64) × Bool)) : SailM Unit := do
  sail_assert (num_triggers >b 0) "extensions/Sdtrig/sdtrig_control.sail:601.25-601.26"
  let max_pending_priority : LeanRV64D.trigger_priority := min_trigger_priority
  let max_pending_priority ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (num_triggers -i 1)
    let mut loop_vars := max_pending_priority
    for i in [loop_i_lower:loop_i_upper:1]i do
      let max_pending_priority := loop_vars
      loop_vars ← do
        let t ← do (pure (GetElem?.getElem! (← readReg triggers) i))
        match (GetElem?.getElem! (← readReg triggers) i) with
        | .T_mcontrol6 s =>
          (if ((not s.chain) : Bool)
          then
            (match s.match_info with
            | .some { hit := hit, chain_priority := chain_priority, tval := g__47, priv := g__48, mvariant := g__49, is_gva := g__50 } =>
              (if ((hit == Hit_before) : Bool)
              then (pure (Max.max max_pending_priority chain_priority))
              else (pure max_pending_priority))
            | _ => (pure max_pending_priority))
          else (pure max_pending_priority))
        | _ => (pure max_pending_priority)
    (pure loop_vars) ) : SailM Nat )
  sail_assert (max_pending_priority != min_trigger_priority) "extensions/Sdtrig/sdtrig_control.sail:626.53-626.54"
  let loop_i_lower := 0
  let loop_i_upper := (num_triggers -i 1)
  let mut loop_vars_1 := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars_1
    loop_vars_1 ← do
      let t ← do (pure (GetElem?.getElem! (← readReg triggers) i))
      match (GetElem?.getElem! (← readReg triggers) i) with
      | .T_mcontrol6 s =>
        (do
          match s.match_info with
          | .some { hit := hit, chain_priority := chain_priority, tval := g__51, priv := g__52, mvariant := g__53, is_gva := g__54 } =>
            (do
              if ((hit == Hit_before) : Bool)
              then
                (do
                  if (((not s.chain) && ((chain_priority == max_pending_priority) : Bool)) : Bool)
                  then
                    (do
                      let _ : Unit :=
                        if ((get_config_print_trigger ()) : Bool)
                        then
                          (print_endline
                            (HAppend.hAppend "Fired "
                              (HAppend.hAppend (trigger_name t)
                                (HAppend.hAppend " at index #"
                                  (HAppend.hAppend (Int.repr i)
                                    (HAppend.hAppend " with action "
                                      (trigger_action_name_forwards s.action)))))))
                        else ()
                      let _ : Unit := (trigger_fire_callback i)
                      writeReg triggers (vectorUpdate (← readReg triggers) i
                        (T_mcontrol6 { s with hit := hit, match_info := none })))
                  else
                    writeReg triggers (vectorUpdate (← readReg triggers) i
                      (T_mcontrol6 { s with match_info := none })))
              else (pure ()))
          | _ => (pure ()))
      | _ => (pure ())
  (pure loop_vars_1)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def fire_trigger_after (idx : Nat) : SailM Bool := do
  let (t, action, fired) ← (( do
    match (GetElem?.getElem! (← readReg triggers) idx) with
    | .T_icount t =>
      (let t :=
        if (t.cfg.count_is_hardwired_one : Bool)
        then
          (let modes : trigger_privilege_modes :=
            { m := false
              s := false
              u := false
              vs := false
              vu := false }
          { t with modes := modes })
        else t
      (pure ((T_icount { t with pending := false, hit := true }), t.action, true)))
    | .T_itrigger t => (pure ((T_itrigger { t with pending := false }), t.action, true))
    | .T_etrigger t => (pure ((T_etrigger { t with pending := false }), t.action, true))
    | .T_mcontrol6 t =>
      (match t.match_info with
      | .some _ =>
        (let fire := (not t.chain)
        (pure ((T_mcontrol6
            { t with hit := 
                       if (fire : Bool)
                       then Hit_imm_after
                       else t.hit,
                     match_info := none }), t.action, fire)))
      | none => (pure ((T_mcontrol6 t), t.action, false)))
    | .T_disabled _ =>
      (internal_error "extensions/Sdtrig/sdtrig_control.sail" 681 "Disabled triggers cannot fire.")
    ) : SailM (Trigger × Trig_Action × Bool) )
  writeReg triggers (vectorUpdate (← readReg triggers) idx t)
  let _ : Unit :=
    if (fired : Bool)
    then
      (let _ : Unit :=
        if ((get_config_print_trigger ()) : Bool)
        then
          (print_endline
            (HAppend.hAppend "Fired "
              (HAppend.hAppend (trigger_name t)
                (HAppend.hAppend " at index #"
                  (HAppend.hAppend (Int.repr idx)
                    (HAppend.hAppend " with action " (trigger_action_name_forwards action)))))))
        else ()
      (trigger_fire_callback idx))
    else ()
  (pure fired)

def find_highest_priority_pending_trigger (priv : Privilege) : SailM (Option (Trig_Action × Nat × (BitVec 64) × Bool)) := do
  if ((not (← (currentlyEnabled Ext_Sdtrig))) : Bool)
  then (pure none)
  else
    (do
      sail_assert (num_triggers >b 0) "extensions/Sdtrig/sdtrig_control.sail:702.25-702.26"
      let max_pending_priority : LeanRV64D.trigger_priority := min_trigger_priority
      let max_pending_priority ← (( do
        let loop_i_lower := 0
        let loop_i_upper := (num_triggers -i 1)
        let mut loop_vars := max_pending_priority
        for i in [loop_i_lower:loop_i_upper:1]i do
          let max_pending_priority := loop_vars
          loop_vars ← do
            match (GetElem?.getElem! (← readReg triggers) i) with
            | .T_disabled _ => (pure max_pending_priority)
            | .T_icount t =>
              (do
                if ((←((pure t.pending) <&&> (do
                     (icount_match t priv (← (prevent_reentrance TA_Breakpoint priv)))))) : Bool)
                then (pure (Max.max max_pending_priority t.priority))
                else (pure max_pending_priority))
            | .T_itrigger t =>
              (do
                if ((←((pure t.pending) <&&> (do
                     (pure (not (← (prevent_reentrance t.action priv))))))) : Bool)
                then (pure (Max.max max_pending_priority t.priority))
                else (pure max_pending_priority))
            | .T_etrigger t =>
              (do
                if ((←((pure t.pending) <&&> (do
                     (pure (not (← (prevent_reentrance t.action priv))))))) : Bool)
                then (pure (Max.max max_pending_priority t.priority))
                else (pure max_pending_priority))
            | .T_mcontrol6 t =>
              (if ((not t.chain) : Bool)
              then
                (match t.match_info with
                | .some { hit := hit, chain_priority := chain_priority, priv := match_priv, tval := _, mvariant := _, is_gva := _ } =>
                  (if (((hit == Hit_imm_after) && (match_priv == priv)) : Bool)
                  then (pure (Max.max max_pending_priority chain_priority))
                  else (pure max_pending_priority))
                | none => (pure max_pending_priority))
              else (pure max_pending_priority))
        (pure loop_vars) ) : SailM Nat )
      if ((max_pending_priority == min_trigger_priority) : Bool)
      then (pure none)
      else
        (do
          let found_pending : Bool := false
          let pending_index : trigger_index := 0
          let pending_action : Trig_Action := TA_Breakpoint
          let pending_tval : xlenbits := (zeros (n := 64))
          let pending_is_gva : Bool := false
          let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) ← (( do
            let loop_i_lower := 0
            let loop_i_upper := (num_triggers -i 1)
            let mut loop_vars_1 := (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)
            for i in [loop_i_lower:loop_i_upper:1]i do
              let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) := loop_vars_1
              loop_vars_1 ← do
                let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) ← (( do
                  match (GetElem?.getElem! (← readReg triggers) i) with
                  | .T_disabled _ =>
                    (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval))
                  | .T_icount t =>
                    (do
                      sail_assert (zopz0zJzJzK t.pending t.active) "extensions/Sdtrig/sdtrig_control.sail:761.37-761.38"
                      let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) ← (( do
                        if ((←((pure t.pending) <&&> (do
                             (icount_match t priv (← (prevent_reentrance TA_Breakpoint priv)))))) : Bool)
                        then
                          (do
                            sail_assert (t.priority == max_pending_priority) "extensions/Sdtrig/sdtrig_control.sail:764.51-764.52"
                            let found_pending : Bool := true
                            let pending_index : trigger_index := i
                            let pending_action : Trig_Action := t.action
                            let (pending_is_gva, pending_tval) : (Bool × (BitVec 64)) :=
                              if ((pending_action == TA_Breakpoint) : Bool)
                              then
                                (let pending_tval : xlenbits := (zeros (n := 64))
                                let pending_is_gva : Bool := false
                                (pending_is_gva, pending_tval))
                              else (pending_is_gva, pending_tval)
                            let fired ← do (fire_trigger_after i)
                            sail_assert fired "extensions/Sdtrig/sdtrig_control.sail:773.22-773.23"
                            (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                        else
                          (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval))
                        ) : SailM (Bool × Trig_Action × Nat × Bool × (BitVec 64)) )
                      (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                  | .T_itrigger t =>
                    (do
                      let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) ← (( do
                        if ((←((pure t.pending) <&&> (do
                             (pure (not (← (prevent_reentrance t.action priv))))))) : Bool)
                        then
                          (do
                            sail_assert (t.priority == max_pending_priority) "extensions/Sdtrig/sdtrig_control.sail:779.51-779.52"
                            let found_pending : Bool := true
                            let pending_index : trigger_index := i
                            let pending_action : Trig_Action := t.action
                            let (pending_is_gva, pending_tval) : (Bool × (BitVec 64)) :=
                              if ((pending_action == TA_Breakpoint) : Bool)
                              then
                                (let pending_tval : xlenbits := (zeros (n := 64))
                                let pending_is_gva : Bool := false
                                (pending_is_gva, pending_tval))
                              else (pending_is_gva, pending_tval)
                            let fired ← do (fire_trigger_after i)
                            sail_assert fired "extensions/Sdtrig/sdtrig_control.sail:788.22-788.23"
                            (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                        else
                          (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval))
                        ) : SailM (Bool × Trig_Action × Nat × Bool × (BitVec 64)) )
                      (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                  | .T_etrigger t =>
                    (do
                      let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) ← (( do
                        if ((←((pure t.pending) <&&> (do
                             (pure (not (← (prevent_reentrance t.action priv))))))) : Bool)
                        then
                          (do
                            sail_assert (t.priority == max_pending_priority) "extensions/Sdtrig/sdtrig_control.sail:793.51-793.52"
                            let found_pending : Bool := true
                            let pending_index : trigger_index := i
                            let pending_action : Trig_Action := t.action
                            let (pending_is_gva, pending_tval) : (Bool × (BitVec 64)) :=
                              if ((pending_action == TA_Breakpoint) : Bool)
                              then
                                (let pending_tval : xlenbits := (zeros (n := 64))
                                let pending_is_gva : Bool := false
                                (pending_is_gva, pending_tval))
                              else (pending_is_gva, pending_tval)
                            let fired ← do (fire_trigger_after i)
                            sail_assert fired "extensions/Sdtrig/sdtrig_control.sail:802.22-802.23"
                            (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                        else
                          (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval))
                        ) : SailM (Bool × Trig_Action × Nat × Bool × (BitVec 64)) )
                      (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                  | .T_mcontrol6 t =>
                    (do
                      let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) ← (( do
                        match t.match_info with
                        | .some { tval := tval, is_gva := is_gva, hit := hit, chain_priority := chain_priority, priv := match_priv, mvariant := _ } =>
                          (do
                            let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) ← (( do
                              if (((hit == Hit_imm_after) && ((match_priv == priv) && ((chain_priority == max_pending_priority) : Bool))) : Bool)
                              then
                                (do
                                  sail_assert (not (← (prevent_reentrance t.action priv))) "extensions/Sdtrig/sdtrig_control.sail:811.60-811.61"
                                  let fired ← do (fire_trigger_after i)
                                  let (found_pending, pending_action, pending_index, pending_is_gva, pending_tval) : (Bool × Trig_Action × Nat × Bool × (BitVec 64)) :=
                                    if (fired : Bool)
                                    then
                                      (let found_pending : Bool := true
                                      let pending_index : trigger_index := i
                                      let pending_action : Trig_Action := t.action
                                      let (pending_is_gva, pending_tval) : (Bool × (BitVec 64)) :=
                                        if ((pending_action == TA_Breakpoint) : Bool)
                                        then
                                          (let pending_tval : xlenbits := tval
                                          let pending_is_gva : Bool := is_gva
                                          (pending_is_gva, pending_tval))
                                        else (pending_is_gva, pending_tval)
                                      (found_pending, pending_action, pending_index, pending_is_gva, pending_tval))
                                    else
                                      (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)
                                  (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                              else
                                (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval))
                              ) : SailM (Bool × Trig_Action × Nat × Bool × (BitVec 64)) )
                            (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                        | none =>
                          (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval))
                        ) : SailM (Bool × Trig_Action × Nat × Bool × (BitVec 64)) )
                      (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval)))
                  ) : SailM (Bool × Trig_Action × Nat × Bool × (BitVec 64)) )
                (pure (found_pending, pending_action, pending_index, pending_is_gva, pending_tval))
            (pure loop_vars_1) ) : SailM (Bool × Trig_Action × Nat × Bool × (BitVec 64)) )
          if (found_pending : Bool)
          then (pure (some (pending_action, pending_index, pending_tval, pending_is_gva)))
          else (pure none)))

def new_chain_state (s : MControl6) : SailM loop_chain_state := do
  sail_assert (not s.chain) "extensions/Sdtrig/sdtrig_control.sail:839.21-839.22"
  if ((is_some s.match_info) : Bool)
  then (pure InChainWithMatch)
  else (pure InChainWithoutMatch)

def update_triggers (_ : Unit) : SailM Unit := do
  if ((not (← (currentlyEnabled Ext_Sdtrig))) : Bool)
  then
    (do
      sail_assert (is_none (← readReg written_trigger_index)) "extensions/Sdtrig/sdtrig_control.sail:845.41-845.42")
  else
    (do
      let _ ← (( do
        match (← readReg written_trigger_index) with
        | none => (pure ())
        | .some (idx, .TDATA1) =>
          (do
            let _ ← (( do
              match (GetElem?.getElem! (← readReg triggers) idx) with
              | .T_icount t =>
                (do
                  match t.new_count with
                  | .some c =>
                    writeReg triggers (vectorUpdate (← readReg triggers) idx
                      (T_icount { t with count := c, new_count := none, active := true }))
                  | none =>
                    sail_assert t.active "extensions/Sdtrig/sdtrig_control.sail:855.36-855.37")
              | _ => (pure ()) ) : SailM Unit )
            writeReg written_trigger_index none)
        | .some _ => writeReg written_trigger_index none ) : SailM Unit )
      sail_assert (num_triggers >b 0) "extensions/Sdtrig/sdtrig_control.sail:868.25-868.26"
      let chain_state ← (( do
        match (GetElem?.getElem! (← readReg triggers) (num_triggers -i 1)) with
        | .T_mcontrol6 s =>
          (do
            if (s.chain : Bool)
            then (pure InChainWithoutMatch)
            else (new_chain_state s))
        | _ => (pure NotInChain) ) : SailM loop_chain_state )
      let chain_state ← (( do
        let loop_i_lower := 0
        let loop_i_upper := (num_triggers -i 1)
        let mut loop_vars := chain_state
        for i in [loop_i_upper:loop_i_lower:-1]i do
          let chain_state := loop_vars
          loop_vars ← do
            match (GetElem?.getElem! (← readReg triggers) i) with
            | .T_mcontrol6 s =>
              (do
                match chain_state with
                | .InChainWithoutMatch =>
                  (do
                    if (s.chain : Bool)
                    then
                      (do
                        writeReg triggers (vectorUpdate (← readReg triggers) i
                          (T_mcontrol6 { s with match_info := none }))
                        (pure chain_state))
                    else (do (new_chain_state s)))
                | .InChainWithMatch =>
                  (do
                    if (s.chain : Bool)
                    then
                      (do
                        sail_assert (is_some s.match_info) "extensions/Sdtrig/sdtrig_control.sail:883.61-883.62"
                        (pure chain_state))
                    else (do (new_chain_state s)))
                | .NotInChain =>
                  (do
                    if (s.chain : Bool)
                    then
                      (do
                        writeReg triggers (vectorUpdate (← readReg triggers) i
                          (T_mcontrol6 { s with match_info := none }))
                        (pure InChainWithoutMatch))
                    else (do (new_chain_state s))))
            | _ => (pure NotInChain)
        (pure loop_vars) ) : SailM loop_chain_state )
      (pure ()))

