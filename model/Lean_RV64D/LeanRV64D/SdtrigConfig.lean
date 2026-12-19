import LeanRV64D.LeanRV64D
import LeanRV64D.Flow
import LeanRV64D.Arith
import LeanRV64D.Prelude
import LeanRV64D.Errors
import LeanRV64D.Xlen
import LeanRV64D.PlatformConfig
import LeanRV64D.SdtrigBaseTypes
import LeanRV64D.SdtrigTypeUtils
import LeanRV64D.SdtrigConfigTypes
import LeanRV64D.SdtrigConfigUtils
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

def make_disabled_trigger (tdata1 : (BitVec 64)) (tdata2 : (BitVec 64)) (textra : TExtra) : Trigger :=
  (T_disabled
    { dmode := false
      data := (_get_TData1_data tdata1)
      tdata2 := tdata2
      textra := textra })

def is_supported_textra (opt_cfg : (Option textra_config)) (textra : TExtra) : Bool :=
  match opt_cfg with
  | none => ((TExtra_to_bits textra) == (zeros (n := 64)))
  | .some cfg =>
    ((zopz0zJzJzK (textra.mhselect != (zeros (n := 3)))
        (cfg.mhselect.mcontext_match || cfg.mhselect.vmid_match)) && ((zopz0zJzJzK
          (textra.sselect != (zeros (n := 2)))
          (cfg.sselect.scontext_match || cfg.sselect.asid_match)) && (zopz0zJzJzK
          (textra.sbytemask != (zeros (n := 4))) cfg.sselect.scontext_match)))

def legalize_trigger_privilege_modes (allowed_modes : trigger_privilege_modes) (modes : trigger_privilege_modes) : SailM trigger_privilege_modes := do
  (pure { modes with vs := ← (do 
                       if ((←((pure allowed_modes.vs) <&&> (do
                            (currentlyEnabled Ext_H)))) : Bool)
                       then (pure modes.vs)
                       else (pure false)),
                     vu := ← (do 
                       if ((←((pure allowed_modes.vu) <&&> (do
                            (currentlyEnabled Ext_H)))) : Bool)
                       then (pure modes.vu)
                       else (pure false)),
                     m := 
                       if (allowed_modes.m : Bool)
                       then modes.m
                       else false,
                     s := ← (do 
                       if ((←((pure allowed_modes.s) <&&> (do
                            (currentlyEnabled Ext_S)))) : Bool)
                       then (pure modes.s)
                       else (pure false)),
                     u := ← (do 
                       if ((←((pure allowed_modes.u) <&&> (do
                            (currentlyEnabled Ext_U)))) : Bool)
                       then (pure modes.u)
                       else (pure false)) })

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def allow_chain_at (idx : Nat) : SailM Bool := do
  let prev_chain_length : Nat := 0
  let in_chain : Bool := true
  let (in_chain, prev_chain_length) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (idx -i 1)
    let mut loop_vars := (in_chain, prev_chain_length)
    for i in [loop_i_upper:loop_i_lower:-1]i do
      let (in_chain, prev_chain_length) := loop_vars
      loop_vars ← do
        let (in_chain, prev_chain_length) ← (( do
          if (in_chain : Bool)
          then
            (do
              let (in_chain, prev_chain_length) ← (( do
                if ((trigger_is_in_chain (GetElem?.getElem! (← readReg triggers) i)) : Bool)
                then
                  (let prev_chain_length : Nat := (prev_chain_length +i 1)
                  (pure (in_chain, prev_chain_length)))
                else
                  (let in_chain : Bool := false
                  (pure (in_chain, prev_chain_length))) ) : SailM (Bool × Nat) )
              (pure (in_chain, prev_chain_length)))
          else (pure (in_chain, prev_chain_length)) ) : SailM (Bool × Nat) )
        (pure (in_chain, prev_chain_length))
    (pure loop_vars) ) : SailM (Bool × Nat) )
  let next_chain_length : Nat := 0
  let in_chain : Bool := true
  let (in_chain, next_chain_length) ← (( do
    let loop_i_lower := (idx +i 1)
    let loop_i_upper := (num_triggers -i 1)
    let mut loop_vars_1 := (in_chain, next_chain_length)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (in_chain, next_chain_length) := loop_vars_1
      loop_vars_1 ← do
        let (in_chain, next_chain_length) ← (( do
          if (in_chain : Bool)
          then
            (do
              let next_chain_length : Nat := (next_chain_length +i 1)
              let in_chain ← do
                (pure (trigger_is_in_chain (GetElem?.getElem! (← readReg triggers) i)))
              (pure (in_chain, next_chain_length)))
          else (pure (in_chain, next_chain_length)) ) : SailM (Bool × Nat) )
        (pure (in_chain, next_chain_length))
    (pure loop_vars_1) ) : SailM (Bool × Nat) )
  (pure (((prev_chain_length +i 1) +i next_chain_length) ≤b sdtrig_max_chain_limit))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def make_trigger (idx : Nat) (tdata1 : (BitVec 64)) (tdata2 : (BitVec 64)) (textra : TExtra) : SailM Trigger := SailME.run do
  let tt := (_get_TData1_trig_type tdata1)
  if ((not (is_legal_trigger_type tt)) : Bool)
  then
    (let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend "Cannot create unsupported trigger type "
            (HAppend.hAppend (BitVec.toFormatted tt) ".")))
      else ()
    (pure (make_disabled_trigger tdata1 tdata2 textra)))
  else
    (do
      let tt := (trig_type_bits_forwards tt)
      if ((tt == TT_disabled) : Bool)
      then
        (let _ : Unit :=
          if ((get_config_print_trigger ()) : Bool)
          then
            (print_endline
              (HAppend.hAppend "Disabling trigger at index " (HAppend.hAppend (Int.repr idx) ".")))
          else ()
        (pure (make_disabled_trigger tdata1 tdata2 textra)))
      else
        (do
          let cfg ← (( do
            match (find_trigger_config_at tt idx configured_triggers) with
            | none =>
              SailME.throw (let _ : Unit :=
                  if ((get_config_print_trigger ()) : Bool)
                  then
                    (print_endline
                      (HAppend.hAppend "Cannot create trigger type "
                        (HAppend.hAppend (trig_type_name_forwards tt)
                          (HAppend.hAppend " at index " (HAppend.hAppend (Int.repr idx) ".")))))
                  else ()
                (make_disabled_trigger tdata1 tdata2 textra) : Trigger)
            | .some cfg => (pure cfg) ) : SailME Trigger trigger_config )
          let textra_bits := (TExtra_to_bits textra)
          match tt with
          | .TT_icount =>
            (do
              let cfg ← (( do
                match (get_icount_config cfg) with
                | .some cfg => (pure cfg)
                | none =>
                  (internal_error "extensions/Sdtrig/sdtrig_config.sail" 72
                    "unexpected trigger config found for icount") ) : SailME Trigger icount_config )
              let v := (Mk_ICount_bits tdata1)
              let act := (_get_ICount_bits_action v)
              let count :=
                if (cfg.count_is_hardwired_one : Bool)
                then (zero_extend (m := 14) 0x1#4)
                else (_get_ICount_bits_count v)
              let is_action_supported ← do (is_supported_action act)
              let is_textra_supported := (is_supported_textra cfg.textra_cfg textra)
              let is_valid_config := (is_action_supported && is_textra_supported)
              if (is_valid_config : Bool)
              then
                (do
                  let modes :=
                    (trigger_privilege_modes_of_bits (_get_ICount_bits_vs v) (_get_ICount_bits_vu v)
                      (_get_ICount_bits_m v) (_get_ICount_bits_s v) (_get_ICount_bits_u v))
                  (pure (T_icount
                      { cfg := cfg
                        dmode := false
                        hit := (bool_bit_backwards (_get_ICount_bits_hit v))
                        count := count
                        new_count := (some count)
                        pending := (bool_bit_backwards (_get_ICount_bits_pending v))
                        modes := ← (do (legalize_trigger_privilege_modes cfg.allowed_modes modes))
                        action := ← (do (trig_action_forwards act))
                        active := false
                        tdata2 := tdata2
                        textra := textra
                        priority := ← (do (trigger_priority tt)) })))
              else
                (let _ : Unit :=
                  if ((get_config_print_trigger ()) : Bool)
                  then
                    (let _ : Unit :=
                      if ((not is_action_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " due to unsupported action "
                                (HAppend.hAppend (BitVec.toFormatted act) ".")))))
                      else ()
                    if ((not is_textra_supported) : Bool)
                    then
                      (print_endline
                        (HAppend.hAppend "Cannot create trigger type "
                          (HAppend.hAppend (trig_type_name_forwards tt)
                            " due to unsupported textra.")))
                    else ())
                  else ()
                (pure (make_disabled_trigger tdata1 tdata2 textra))))
          | .TT_itrigger =>
            (do
              let cfg ← (( do
                match (get_itrigger_config cfg) with
                | .some cfg => (pure cfg)
                | none =>
                  (internal_error "extensions/Sdtrig/sdtrig_config.sail" 113
                    "unexpected trigger config found for itrigger") ) : SailME Trigger
                itrigger_config )
              let v := (Mk_IETrigger_bits tdata1)
              let act := (_get_IETrigger_bits_action v)
              let is_action_supported ← do (is_supported_action act)
              let is_interrupts_supported := ((tdata2 &&& cfg.supported_interrupts) == tdata2)
              let is_textra_supported := (is_supported_textra cfg.textra_cfg textra)
              let is_valid_config :=
                (is_action_supported && (is_interrupts_supported && is_textra_supported))
              if (is_valid_config : Bool)
              then
                (do
                  let modes :=
                    (trigger_privilege_modes_of_bits (_get_IETrigger_bits_vs v)
                      (_get_IETrigger_bits_vu v) (_get_IETrigger_bits_m v) (_get_IETrigger_bits_s v)
                      (_get_IETrigger_bits_u v))
                  (pure (T_itrigger
                      { cfg := cfg
                        dmode := false
                        hit := (bool_bit_backwards (_get_IETrigger_bits_hit v))
                        nmi := false
                        modes := ← (do (legalize_trigger_privilege_modes cfg.allowed_modes modes))
                        action := ← (do (trig_action_forwards act))
                        tdata2 := tdata2
                        textra := textra
                        pending := false
                        priority := ← (do (trigger_priority tt)) })))
              else
                (let _ : Unit :=
                  if ((get_config_print_trigger ()) : Bool)
                  then
                    (let _ : Unit :=
                      if ((not is_action_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " with unsupported action "
                                (HAppend.hAppend (BitVec.toFormatted act) ".")))))
                      else ()
                    let _ : Unit :=
                      if ((not is_interrupts_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " with unsupported interrupts "
                                (HAppend.hAppend (BitVec.toFormatted tdata2)
                                  (HAppend.hAppend " (supported = "
                                    (HAppend.hAppend (BitVec.toFormatted cfg.supported_interrupts)
                                      ").")))))))
                      else ()
                    if ((not is_textra_supported) : Bool)
                    then
                      (print_endline
                        (HAppend.hAppend "Cannot create trigger type "
                          (HAppend.hAppend (trig_type_name_forwards tt)
                            " due to unsupported textra.")))
                    else ())
                  else ()
                (pure (make_disabled_trigger tdata1 tdata2 textra))))
          | .TT_etrigger =>
            (do
              let cfg ← (( do
                match (get_etrigger_config cfg) with
                | .some cfg => (pure cfg)
                | none =>
                  (internal_error "extensions/Sdtrig/sdtrig_config.sail" 154
                    "unexpected trigger config found for etrigger") ) : SailME Trigger
                etrigger_config )
              let v := (Mk_IETrigger_bits tdata1)
              let act := (_get_IETrigger_bits_action v)
              let is_action_supported ← do (is_supported_action act)
              let is_exceptions_supported := ((tdata2 &&& cfg.supported_exceptions) == tdata2)
              let is_textra_supported := (is_supported_textra cfg.textra_cfg textra)
              let is_valid_config :=
                (is_action_supported && (is_exceptions_supported && is_textra_supported))
              if (is_valid_config : Bool)
              then
                (do
                  let modes :=
                    (trigger_privilege_modes_of_bits (_get_IETrigger_bits_vs v)
                      (_get_IETrigger_bits_vu v) (_get_IETrigger_bits_m v) (_get_IETrigger_bits_s v)
                      (_get_IETrigger_bits_u v))
                  (pure (T_etrigger
                      { cfg := cfg
                        dmode := false
                        hit := (bool_bit_backwards (_get_IETrigger_bits_hit v))
                        modes := ← (do (legalize_trigger_privilege_modes cfg.allowed_modes modes))
                        action := ← (do (trig_action_forwards act))
                        tdata2 := tdata2
                        textra := textra
                        pending := false
                        priority := ← (do (trigger_priority tt)) })))
              else
                (let _ : Unit :=
                  if ((get_config_print_trigger ()) : Bool)
                  then
                    (let _ : Unit :=
                      if ((not is_action_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " with unsupported action "
                                (HAppend.hAppend (BitVec.toFormatted act) ".")))))
                      else ()
                    let _ : Unit :=
                      if ((not is_exceptions_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " with unsupported exceptions "
                                (HAppend.hAppend (BitVec.toFormatted tdata2)
                                  (HAppend.hAppend " (supported = "
                                    (HAppend.hAppend (BitVec.toFormatted cfg.supported_exceptions)
                                      ").")))))))
                      else ()
                    if ((not is_textra_supported) : Bool)
                    then
                      (print_endline
                        (HAppend.hAppend "Cannot create trigger type "
                          (HAppend.hAppend (trig_type_name_forwards tt)
                            " due to unsupported textra.")))
                    else ())
                  else ()
                (pure (make_disabled_trigger tdata1 tdata2 textra))))
          | .TT_mcontrol6 =>
            (do
              let cfg ← (( do
                match (get_mcontrol6_config cfg) with
                | .some cfg => (pure cfg)
                | none =>
                  (internal_error "extensions/Sdtrig/sdtrig_config.sail" 193
                    "unexpected trigger config found for mcontrol6") ) : SailME Trigger
                mcontrol6_config )
              let maskmax := cfg.maskmax6
              sail_assert ((0 <b maskmax) && (maskmax <b xlen)) "extensions/Sdtrig/sdtrig_config.sail:198.41-198.42"
              let v := (Mk_MControl6_bits tdata1)
              let act := (_get_MControl6_bits_action v)
              let select := (compare_select_bits_forwards (_get_MControl6_bits_select v))
              let t_match := (_get_MControl6_bits_t_match v)
              let is_size_supported ← do
                (is_supported_match_size cfg.supported_address_access_sizes
                  cfg.supported_data_access_sizes (_get_MControl6_bits_size v) select)
              let is_action_supported ← do (is_supported_action (zero_extend (m := 6) act))
              let is_match_supported := (is_legal_match_val t_match)
              let is_compare_value_valid ← do
                ((pure is_match_supported) <&&> (do
                  (pure ((←((pure (bne (← (trig_match_val_forwards t_match)) TM_NAPOT)) <&&> (do
                        (pure (bne (← (trig_match_val_forwards t_match)) TM_NOT_NAPOT))))) || (is_valid_napot_compare_value
                        tdata2 maskmax)))))
              let is_textra_supported := (is_supported_textra cfg.textra_cfg textra)
              let chain ← do
                if ((cfg.allow_chain && (bool_bit_backwards (_get_MControl6_bits_chain v))) : Bool)
                then (allow_chain_at idx)
                else (pure false)
              let load := (bool_bit_backwards (_get_MControl6_bits_load v))
              let store := (bool_bit_backwards (_get_MControl6_bits_store v))
              let execute := (bool_bit_backwards (_get_MControl6_bits_execute v))
              let (load, store, execute) :=
                (legalize_accesses cfg.allowed_accesses load store execute)
              let accesses_are_supported :=
                (are_supported_accesses cfg.allowed_accesses load store execute)
              let is_valid_config :=
                (is_size_supported && (is_action_supported && (is_match_supported && (is_compare_value_valid && (is_textra_supported && accesses_are_supported)))))
              if (is_valid_config : Bool)
              then
                (do
                  let modes :=
                    (trigger_privilege_modes_of_bits (_get_MControl6_bits_vs v)
                      (_get_MControl6_bits_vu v) (_get_MControl6_bits_m v) (_get_MControl6_bits_s v)
                      (_get_MControl6_bits_u v))
                  (pure (T_mcontrol6
                      { cfg := cfg
                        dmode := false
                        uncertain := false
                        hit := Hit_false
                        select := select
                        size := ← (do (trig_match_size_forwards (_get_MControl6_bits_size v)))
                        action := ← (do (trig_action_forwards (zero_extend (m := 6) act)))
                        chain := chain
                        t_match := ← (do 
                          (trig_match_val_forwards (_get_MControl6_bits_t_match v)))
                        uncertainen := false
                        modes := ← (do (legalize_trigger_privilege_modes cfg.allowed_modes modes))
                        execute := execute
                        store := store
                        load := load
                        tdata2 := tdata2
                        textra := textra
                        match_info := none })))
              else
                (let _ : Unit :=
                  if ((get_config_print_trigger ()) : Bool)
                  then
                    (let _ : Unit :=
                      if ((not is_action_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " with unsupported action "
                                (HAppend.hAppend (BitVec.toFormatted act) ".")))))
                      else ()
                    let _ : Unit :=
                      if ((not is_size_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " with unsupported match size "
                                (HAppend.hAppend (BitVec.toFormatted (_get_MControl6_bits_size v))
                                  ".")))))
                      else ()
                    let _ : Unit :=
                      if ((not is_match_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " with unsupported match "
                                (HAppend.hAppend (BitVec.toFormatted t_match) ".")))))
                      else ()
                    let _ : Unit :=
                      if ((is_match_supported && (not is_size_supported)) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              (HAppend.hAppend " with invalid NAPOT compare value "
                                (HAppend.hAppend (BitVec.toFormatted tdata2) ".")))))
                      else ()
                    let _ : Unit :=
                      if ((not is_textra_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot create trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              " due to unsupported textra.")))
                      else ()
                    if ((not accesses_are_supported) : Bool)
                    then
                      (print_endline
                        (HAppend.hAppend "Cannot create trigger type "
                          (HAppend.hAppend (trig_type_name_forwards tt)
                            " due to an unsupported access combination.")))
                    else ())
                  else ()
                (pure (make_disabled_trigger tdata1 tdata2 textra))))
          | _ =>
            (let _ : Unit :=
              if ((get_config_print_trigger ()) : Bool)
              then
                (print_endline
                  (HAppend.hAppend "Creating disabled trigger for type '"
                    (HAppend.hAppend (trig_type_name_forwards tt) "'.")))
              else ()
            (pure (make_disabled_trigger tdata1 tdata2 textra)))))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def trigger_write_tdata1 (idx : Nat) (t : Trigger) (tdata1 : (BitVec 64)) : SailM Trigger := do
  let tdata1_bitfield := (Mk_TData1 tdata1)
  let trig_type := (_get_TData1_trig_type tdata1_bitfield)
  let disable ← do
    ((pure (tdata1 == (zeros (n := 64)))) <||> (do
      (pure (trig_type == (← (trig_type_bits_backwards TT_disabled))))))
  if (disable : Bool)
  then
    (let newt := (make_disabled_trigger tdata1_bitfield (tdata2_of_trigger t) (textra_of_trigger t))
    let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name newt)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend " (was " (HAppend.hAppend (trigger_name t) ")."))))))
      else ()
    (pure newt))
  else
  (do
  if ((not (is_legal_trigger_type trig_type)) : Bool)
  then
    (let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": unsupported trigger type "
                  (HAppend.hAppend (BitVec.toFormatted trig_type) "."))))))
      else ()
    (pure t))
  else
    (do
      let trig_type := (trig_type_bits_forwards trig_type)
      let cur_type := (trigger_type_of_trigger t)
      if (((bne cur_type TT_disabled) && (bne trig_type cur_type)) : Bool)
      then
        (let _ : Unit :=
          if ((get_config_print_trigger ()) : Bool)
          then
            (print_endline
              (HAppend.hAppend (trigger_name t)
                (HAppend.hAppend " trigger #"
                  (HAppend.hAppend (Int.repr idx)
                    (HAppend.hAppend ": cannot directly change type to "
                      (HAppend.hAppend (trig_type_name_forwards trig_type) "."))))))
          else ()
        (pure t))
      else
        (do
          match t with
          | .T_disabled s =>
            (do
              let newt ← do (make_trigger idx tdata1_bitfield s.tdata2 s.textra)
              let _ : Unit :=
                if ((get_config_print_trigger ()) : Bool)
                then
                  (print_endline
                    (HAppend.hAppend (trigger_name newt)
                      (HAppend.hAppend " trigger #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend ": enabled (was " (HAppend.hAppend (trigger_name t) ")."))))))
                else ()
              (pure newt))
          | .T_icount s =>
            (do
              let cfg := s.cfg
              let data := (Mk_ICount_bits tdata1)
              let hit := (_get_ICount_bits_hit data)
              let pending := (_get_ICount_bits_pending data)
              let count :=
                if (cfg.count_is_hardwired_one : Bool)
                then (zero_extend (m := 14) 0x1#4)
                else (_get_ICount_bits_count data)
              let modes :=
                (trigger_privilege_modes_of_bits (_get_ICount_bits_vs data)
                  (_get_ICount_bits_vu data) (_get_ICount_bits_m data) (_get_ICount_bits_s data)
                  (_get_ICount_bits_u data))
              let s ← do
                (pure { s with modes := ← (do 
                                 (legalize_trigger_privilege_modes cfg.allowed_modes modes)) })
              let _ : Unit :=
                if ((get_config_print_trigger ()) : Bool)
                then
                  (print_endline
                    (HAppend.hAppend (trigger_name t)
                      (HAppend.hAppend " trigger #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend ": hit <- "
                            (HAppend.hAppend (BitVec.toFormatted hit)
                              (HAppend.hAppend ", count <- " (BitVec.toFormatted count))))))))
                else ()
              (pure (T_icount
                  { s with hit := (bool_bit_backwards hit),
                           pending := (bool_bit_backwards pending),
                           new_count := (some count) })))
          | .T_itrigger s =>
            (do
              let cfg := s.cfg
              let data := (Mk_IETrigger_bits tdata1)
              let hit := (_get_IETrigger_bits_hit data)
              let modes :=
                (trigger_privilege_modes_of_bits (_get_IETrigger_bits_vs data)
                  (_get_IETrigger_bits_vu data) (_get_IETrigger_bits_m data)
                  (_get_IETrigger_bits_s data) (_get_IETrigger_bits_u data))
              let s ← do
                (pure { s with modes := ← (do 
                                 (legalize_trigger_privilege_modes cfg.allowed_modes modes)) })
              let _ : Unit :=
                if ((get_config_print_trigger ()) : Bool)
                then
                  (print_endline
                    (HAppend.hAppend (trigger_name t)
                      (HAppend.hAppend " trigger #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend ": hit <- " (BitVec.toFormatted hit))))))
                else ()
              (pure (T_itrigger { s with hit := (bool_bit_backwards hit) })))
          | .T_etrigger s =>
            (do
              let cfg := s.cfg
              let data := (Mk_IETrigger_bits tdata1)
              let hit := (_get_IETrigger_bits_hit data)
              let modes :=
                (trigger_privilege_modes_of_bits (_get_IETrigger_bits_vs data)
                  (_get_IETrigger_bits_vu data) (_get_IETrigger_bits_m data)
                  (_get_IETrigger_bits_s data) (_get_IETrigger_bits_u data))
              let s ← do
                (pure { s with modes := ← (do 
                                 (legalize_trigger_privilege_modes cfg.allowed_modes modes)) })
              let _ : Unit :=
                if ((get_config_print_trigger ()) : Bool)
                then
                  (print_endline
                    (HAppend.hAppend (trigger_name t)
                      (HAppend.hAppend " trigger #"
                        (HAppend.hAppend (Int.repr idx)
                          (HAppend.hAppend ": hit <- " (BitVec.toFormatted hit))))))
                else ()
              (pure (T_etrigger { s with hit := (bool_bit_backwards hit) })))
          | .T_mcontrol6 s =>
            (do
              let cfg := s.cfg
              let maskmax := cfg.maskmax6
              sail_assert ((0 <b maskmax) && (maskmax <b xlen)) "extensions/Sdtrig/sdtrig_config.sail:363.41-363.42"
              let data := (Mk_MControl6_bits tdata1)
              let act := (_get_MControl6_bits_action data)
              let select := (compare_select_bits_forwards (_get_MControl6_bits_select data))
              let hit :=
                (hit_bits_forwards
                  ((_get_MControl6_bits_hit1 data) +++ (_get_MControl6_bits_hit0 data)))
              let t_match := (_get_MControl6_bits_t_match data)
              let is_size_supported ← do
                (is_supported_match_size cfg.supported_address_access_sizes
                  cfg.supported_data_access_sizes (_get_MControl6_bits_size data) select)
              let is_action_supported ← do (is_supported_action (zero_extend (m := 6) act))
              let is_match_supported := (is_legal_match_val t_match)
              let is_compare_value_valid ← do
                ((pure is_match_supported) <&&> (do
                  (pure ((←((pure (bne (← (trig_match_val_forwards t_match)) TM_NAPOT)) <&&> (do
                        (pure (bne (← (trig_match_val_forwards t_match)) TM_NOT_NAPOT))))) || (is_valid_napot_compare_value
                        s.tdata2 maskmax)))))
              let load := (bool_bit_backwards (_get_MControl6_bits_load data))
              let store := (bool_bit_backwards (_get_MControl6_bits_store data))
              let execute := (bool_bit_backwards (_get_MControl6_bits_execute data))
              let (load, store, execute) :=
                (legalize_accesses cfg.allowed_accesses load store execute)
              let accesses_are_supported :=
                (are_supported_accesses cfg.allowed_accesses load store execute)
              let is_valid_config :=
                (is_size_supported && (is_action_supported && (is_match_supported && (is_compare_value_valid && accesses_are_supported))))
              let s ← do
                if (is_valid_config : Bool)
                then
                  (do
                    let _ : Unit :=
                      if ((get_config_print_trigger ()) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend (trigger_name t)
                            (HAppend.hAppend " trigger #"
                              (HAppend.hAppend (Int.repr idx)
                                (HAppend.hAppend ": reconfigured with hit <- "
                                  (hit_name_forwards hit))))))
                      else ()
                    let modes :=
                      (trigger_privilege_modes_of_bits (_get_MControl6_bits_vs data)
                        (_get_MControl6_bits_vu data) (_get_MControl6_bits_m data)
                        (_get_MControl6_bits_s data) (_get_MControl6_bits_u data))
                    (pure { s with hit := hit,
                                   select := select,
                                   size := ← (do 
                                     (trig_match_size_forwards (_get_MControl6_bits_size data))),
                                   action := ← (do 
                                     (trig_action_forwards (zero_extend (m := 6) act))),
                                   t_match := ← (do (trig_match_val_forwards t_match)),
                                   modes := ← (do 
                                     (legalize_trigger_privilege_modes cfg.allowed_modes modes)),
                                   load := load,
                                   store := store,
                                   execute := execute }))
                else
                  (let _ : Unit :=
                    if ((get_config_print_trigger ()) : Bool)
                    then
                      (let tt := TT_mcontrol6
                      let _ : Unit :=
                        if ((not is_action_supported) : Bool)
                        then
                          (print_endline
                            (HAppend.hAppend "Cannot reconfigure trigger type "
                              (HAppend.hAppend (trig_type_name_forwards tt)
                                (HAppend.hAppend " with unsupported action "
                                  (HAppend.hAppend (BitVec.toFormatted act) ".")))))
                        else ()
                      let _ : Unit :=
                        if ((not is_size_supported) : Bool)
                        then
                          (print_endline
                            (HAppend.hAppend "Cannot reconfigure trigger type "
                              (HAppend.hAppend (trig_type_name_forwards tt)
                                (HAppend.hAppend " with unsupported match size "
                                  (HAppend.hAppend
                                    (BitVec.toFormatted (_get_MControl6_bits_size data)) ".")))))
                        else ()
                      let _ : Unit :=
                        if ((not is_match_supported) : Bool)
                        then
                          (print_endline
                            (HAppend.hAppend "Cannot reconfigure trigger type "
                              (HAppend.hAppend (trig_type_name_forwards tt)
                                (HAppend.hAppend " with unsupported match "
                                  (HAppend.hAppend (BitVec.toFormatted t_match) ".")))))
                        else ()
                      let _ : Unit :=
                        if ((is_match_supported && (not is_compare_value_valid)) : Bool)
                        then
                          (print_endline
                            (HAppend.hAppend "Cannot reconfigure trigger type "
                              (HAppend.hAppend (trig_type_name_forwards tt)
                                (HAppend.hAppend " with invalid NAPOT compare value "
                                  (HAppend.hAppend (BitVec.toFormatted s.tdata2) ".")))))
                        else ()
                      if ((not accesses_are_supported) : Bool)
                      then
                        (print_endline
                          (HAppend.hAppend "Cannot reconfigure trigger type "
                            (HAppend.hAppend (trig_type_name_forwards tt)
                              " due to an unsupported access combination.")))
                      else ())
                    else ()
                  (pure s))
              (pure (T_mcontrol6 s))))))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def trigger_write_tdata2 (idx : Nat) (t : Trigger) (tdata2 : (BitVec 64)) : SailM Trigger := do
  match t with
  | .T_disabled s =>
    (let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": tdata2 <- " (BitVec.toFormatted tdata2))))))
      else ()
    (pure (T_disabled { s with tdata2 := tdata2 })))
  | .T_mcontrol6 s =>
    (do
      let maskmax := s.cfg.maskmax6
      sail_assert ((0 <b maskmax) && (maskmax <b xlen)) "extensions/Sdtrig/sdtrig_config.sail:443.41-443.42"
      let legalized :=
        if (((s.t_match == TM_NAPOT) || (s.t_match == TM_NOT_NAPOT)) : Bool)
        then (legalize_napot_compare_value tdata2 maskmax)
        else tdata2
      let _ : Unit :=
        if ((get_config_print_trigger ()) : Bool)
        then
          (print_endline
            (HAppend.hAppend (trigger_name t)
              (HAppend.hAppend " trigger #"
                (HAppend.hAppend (Int.repr idx)
                  (HAppend.hAppend ": tdata2 <- "
                    (HAppend.hAppend (BitVec.toFormatted legalized)
                      (HAppend.hAppend " (write=" (HAppend.hAppend (BitVec.toFormatted tdata2) ")"))))))))
        else ()
      (pure (T_mcontrol6 { s with tdata2 := legalized })))
  | .T_itrigger s =>
    (let legalized := (tdata2 &&& s.cfg.supported_interrupts)
    let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": tdata2 <- "
                  (HAppend.hAppend (BitVec.toFormatted legalized)
                    (HAppend.hAppend " (write=" (HAppend.hAppend (BitVec.toFormatted tdata2) ")"))))))))
      else ()
    (pure (T_itrigger { s with tdata2 := legalized })))
  | .T_etrigger s =>
    (let legalized := (tdata2 &&& s.cfg.supported_exceptions)
    let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": tdata2 <- "
                  (HAppend.hAppend (BitVec.toFormatted legalized)
                    (HAppend.hAppend " (write=" (HAppend.hAppend (BitVec.toFormatted tdata2) ")"))))))))
      else ()
    (pure (T_etrigger { s with tdata2 := legalized })))
  | _ =>
    (let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": ignoring write to tdata2 of " (BitVec.toFormatted tdata2))))))
      else ()
    (pure t))

def update_textra (opt_cfg : (Option textra_config)) (original : TExtra) (tdata3 : (BitVec 64)) : TExtra :=
  match opt_cfg with
  | none => original
  | .some cfg => (make_trigger_textra cfg tdata3)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ (8 - 1) -/
def trigger_write_tdata3 (idx : Nat) (t : Trigger) (tdata3 : (BitVec 64)) : Trigger :=
  match t with
  | .T_disabled s =>
    (let textra := (make_trigger_textra disabled_textra_config tdata3)
    let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": tdata3 <- "
                  (HAppend.hAppend (BitVec.toFormatted (TExtra_to_bits textra))
                    (HAppend.hAppend " (write=" (HAppend.hAppend (BitVec.toFormatted tdata3) ")"))))))))
      else ()
    (T_disabled { s with textra := textra }))
  | .T_icount s =>
    (let textra := (update_textra s.cfg.textra_cfg s.textra tdata3)
    let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": tdata3 <- "
                  (HAppend.hAppend (BitVec.toFormatted (TExtra_to_bits textra))
                    (HAppend.hAppend " (write=" (HAppend.hAppend (BitVec.toFormatted tdata3) ")"))))))))
      else ()
    (T_icount { s with textra := textra }))
  | .T_itrigger s =>
    (let textra := (update_textra s.cfg.textra_cfg s.textra tdata3)
    let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": tdata3 <- "
                  (HAppend.hAppend (BitVec.toFormatted (TExtra_to_bits textra))
                    (HAppend.hAppend " (write=" (HAppend.hAppend (BitVec.toFormatted tdata3) ")"))))))))
      else ()
    (T_itrigger { s with textra := textra }))
  | .T_etrigger s =>
    (let textra := (update_textra s.cfg.textra_cfg s.textra tdata3)
    let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": tdata3 <- "
                  (HAppend.hAppend (BitVec.toFormatted (TExtra_to_bits textra))
                    (HAppend.hAppend " (write=" (HAppend.hAppend (BitVec.toFormatted tdata3) ")"))))))))
      else ()
    (T_etrigger { s with textra := textra }))
  | .T_mcontrol6 s =>
    (let textra := (update_textra s.cfg.textra_cfg s.textra tdata3)
    let _ : Unit :=
      if ((get_config_print_trigger ()) : Bool)
      then
        (print_endline
          (HAppend.hAppend (trigger_name t)
            (HAppend.hAppend " trigger #"
              (HAppend.hAppend (Int.repr idx)
                (HAppend.hAppend ": tdata3 <- "
                  (HAppend.hAppend (BitVec.toFormatted (TExtra_to_bits textra))
                    (HAppend.hAppend " (write=" (HAppend.hAppend (BitVec.toFormatted tdata3) ")"))))))))
      else ()
    (T_mcontrol6 { s with textra := textra }))

