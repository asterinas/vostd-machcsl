import LeanRV64D.Option
import LeanRV64D.Flow
import LeanRV64D.Arith
import LeanRV64D.Prelude
import LeanRV64D.Errors
import LeanRV64D.Xlen
import LeanRV64D.PlatformConfig
import LeanRV64D.Types
import LeanRV64D.VmemTypes
import LeanRV64D.Callbacks
import LeanRV64D.PcAccess
import LeanRV64D.SysRegs
import LeanRV64D.Events
import LeanRV64D.InterruptRegs
import LeanRV64D.SysExceptions
import LeanRV64D.PmpControl
import LeanRV64D.StateenRegs
import LeanRV64D.SdtrigRegs
import LeanRV64D.SdtrigControl
import LeanRV64D.ZicfilpRegs
import LeanRV64D.StateenAccessChecks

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

def effectivePrivilege (access : (MemoryAccessType mem_payload)) (m : (BitVec 64)) (priv : Privilege) : SailM Privilege := do
  if (((not (is_implicit_access access)) && ((_get_Mstatus_MPRV m) == 1#1)) : Bool)
  then
    (privLevel_bits_forwards
      ((_get_Mstatus_MPP m), (if (((_get_Mstatus_MPP m) == 0b11#2) : Bool)
      then 0#1
      else (_get_Mstatus_MPV m))))
  else (pure priv)

def csrAccess (csr : (BitVec 12)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb csr 11 10)

def csrPriv (csr : (BitVec 12)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb csr 9 8)

def privLevel_to_CSR_privbits (p : Privilege) : SailM (BitVec 2) := do
  match p with
  | .User => (pure 0b00#2)
  | .VirtualUser => (pure 0b00#2)
  | .Supervisor =>
    (do
      if ((← (currentlyEnabled Ext_H)) : Bool)
      then (pure 0b10#2)
      else (pure 0b01#2))
  | .VirtualSupervisor => (pure 0b01#2)
  | .Machine => (pure 0b11#2)

def check_CSR_priv (csr : (BitVec 12)) (p : Privilege) : SailM Bool := do
  (pure (zopz0zKzJ_u (← (privLevel_to_CSR_privbits p)) (csrPriv csr)))

def check_CSR_access (csr : (BitVec 12)) (access_type : CSRAccessType) : Bool :=
  (not (((access_type == CSRWrite) || (access_type == CSRReadWrite)) && ((csrAccess csr) == 0b11#2)))

def check_CSR (csr : (BitVec 12)) (p : Privilege) (access_type : CSRAccessType) : SailM Bool := do
  ((check_CSR_priv csr p) <&&> (do
    ((pure (check_CSR_access csr access_type)) <&&> (do
      ((is_CSR_accessible csr p access_type) <&&> (do
        (stateen_allows_CSR_access csr p access_type)))))))

def is_sireg_exception_virtual (priv : Privilege) : SailM Bool := do
  let hs_only ← do
    ((pure ((_get_MEnvcfg_CDE (← readReg menvcfg)) == 1#1)) <&&> (do
      ((pure ((BitVec.toNatInt 0x40#8) ≤b (BitVec.toNatInt (← readReg vsiselect)))) <&&> (do
        (pure ((BitVec.toNatInt (← readReg vsiselect)) ≤b (BitVec.toNatInt 0x5F#8)))))))
  match priv with
  | .VirtualUser => (is_csrind_enabled_by_mstateen0 ())
  | .VirtualSupervisor =>
    ((is_csrind_enabled_by_mstateen0 ()) <&&> (do
      (pure ((not (← (is_csrind_enabled_by_hstateen0 ()))) || hs_only))))
  | _ => (pure false)

def is_CSR_exception_virtual (arg0 : (BitVec 12)) (arg1 : Privilege) (arg2 : CSRAccessType) : SailM Bool := do
  let merge_var := (arg0, arg1, arg2)
  match (merge_var : (BitVec 12 × _ × _)) with
  | (0x008, g__2, g__3) => (pure false)
  | (0x009, g__4, g__5) => (pure false)
  | (0x00A, g__6, g__7) => (pure false)
  | (0x00F, g__8, g__9) => (pure false)
  | (0xC20, g__10, g__11) => (pure false)
  | (0xC21, g__12, g__13) => (pure false)
  | (0xC22, g__14, g__15) => (pure false)
  | (0x680, g__16, g__17) => (pure true)
  | (0x180, g__18, g__19) => (pure true)
  | (0x150, priv, g__20) => (is_sireg_exception_virtual priv)
  | (0x151, priv, g__21) => (is_sireg_exception_virtual priv)
  | (0x152, priv, g__22) => (is_sireg_exception_virtual priv)
  | (0x153, priv, g__23) => (is_sireg_exception_virtual priv)
  | (0x155, priv, g__24) => (is_sireg_exception_virtual priv)
  | (0x156, priv, g__25) => (is_sireg_exception_virtual priv)
  | (0x157, priv, g__26) => (is_sireg_exception_virtual priv)
  | (0x250, g__27, g__28) => (is_csrind_enabled_by_mstateen0 ())
  | (0x251, g__29, g__30) => (is_csrind_enabled_by_mstateen0 ())
  | (0x252, g__31, g__32) => (is_csrind_enabled_by_mstateen0 ())
  | (0x253, g__33, g__34) => (is_csrind_enabled_by_mstateen0 ())
  | (0x255, g__35, g__36) => (is_csrind_enabled_by_mstateen0 ())
  | (0x256, g__37, g__38) => (is_csrind_enabled_by_mstateen0 ())
  | (0x257, g__39, g__40) => (is_csrind_enabled_by_mstateen0 ())
  | (csr, _, access_type) => (check_CSR csr Supervisor access_type)

def check_CSR_result (csr : (BitVec 12)) (p : Privilege) (access_type : CSRAccessType) : SailM CSRCheckResult := do
  if ((← (check_CSR csr p access_type)) : Bool)
  then (pure (CSR_Check_OK ()))
  else
  (do
  if ((←((pure ((p == VirtualSupervisor) || (p == VirtualUser))) <&&> (do
       (is_CSR_exception_virtual csr p access_type)))) : Bool)
  then (pure (CSR_Virtual ()))
  else (pure (CSR_Illegal ())))

def exception_delegatee (e : ExceptionType) (p : Privilege) : SailM Privilege := do
  let idx := (BitVec.toNatInt (exceptionType_bits_forwards e))
  let super ← do (pure (bit_to_bool (BitVec.access (← readReg medeleg) idx)))
  let virtual ← do
    ((pure (bit_to_bool (BitVec.access (← readReg hedeleg) idx))) <&&> (do
      (inVirtualPrivilege ())))
  let deleg ← do
    if (((← (currentlyEnabled Ext_S)) && super) : Bool)
    then
      (do
        if (((← (currentlyEnabled Ext_H)) && virtual) : Bool)
        then (pure VirtualSupervisor)
        else (pure Supervisor))
    else (pure Machine)
  if ((zopz0zKzJ_u (privLevel_to_bits deleg) (privLevel_to_bits p)) : Bool)
  then (pure deleg)
  else (pure p)

def findPendingInterrupt (ip : (BitVec 64)) : (Option InterruptType) :=
  let ip := (Mk_Minterrupts ip)
  if (((_get_Minterrupts_MEI ip) == 1#1) : Bool)
  then (some I_M_External)
  else
  (if (((_get_Minterrupts_MSI ip) == 1#1) : Bool)
  then (some I_M_Software)
  else
  (if (((_get_Minterrupts_MTI ip) == 1#1) : Bool)
  then (some I_M_Timer)
  else
  (if (((_get_Minterrupts_SEI ip) == 1#1) : Bool)
  then (some I_S_External)
  else
  (if (((_get_Minterrupts_SSI ip) == 1#1) : Bool)
  then (some I_S_Software)
  else
  (if (((_get_Minterrupts_STI ip) == 1#1) : Bool)
  then (some I_S_Timer)
  else
  (if (((_get_Minterrupts_SGEI ip) == 1#1) : Bool)
  then (some I_SG_External)
  else
  (if (((_get_Minterrupts_VSEI ip) == 1#1) : Bool)
  then (some I_VS_External)
  else
  (if (((_get_Minterrupts_VSSI ip) == 1#1) : Bool)
  then (some I_VS_Software)
  else
  (if (((_get_Minterrupts_VSTI ip) == 1#1) : Bool)
  then (some I_VS_Timer)
  else
  (if (((_get_Minterrupts_LCOFI ip) == 1#1) : Bool)
  then (some I_COF)
  else none))))))))))

def getPendingSet (priv : Privilege) : SailM (Option ((BitVec 64) × Privilege)) := do
  if (((← readReg mie) == (zeros (n := 64))) : Bool)
  then (pure none)
  else
    (do
      let mideleg_bits ← do
        if ((← (currentlyEnabled Ext_S)) : Bool)
        then readReg mideleg
        else (pure (zeros (n := 64)))
      let hideleg_bits ← do
        if ((← (currentlyEnabled Ext_H)) : Bool)
        then readReg hideleg
        else (pure (zeros (n := 64)))
      let pending ← do (pure ((← (read_mip IncludePlatformInterrupts)) &&& (← readReg mie)))
      let pending_m := (pending &&& (Complement.complement mideleg_bits))
      let pending_s := (pending &&& (mideleg_bits &&& (Complement.complement hideleg_bits)))
      let pending_vs := (pending &&& (mideleg_bits &&& hideleg_bits))
      let mIE ← do
        (pure ((←((pure (priv == Machine)) <&&> (do
              (pure ((_get_Mstatus_MIE (← readReg mstatus)) == 1#1))))) || (bne priv Machine)))
      let sIE ← do
        (pure ((←((pure (priv == Supervisor)) <&&> (do
              (pure ((_get_Mstatus_SIE (← readReg mstatus)) == 1#1))))) || ((priv == User) || ((priv == VirtualSupervisor) || (priv == VirtualUser)))))
      let vsIE ← do
        (pure ((←((pure (priv == VirtualSupervisor)) <&&> (do
              (pure ((_get_Mstatus_SIE (← readReg vsstatus)) == 1#1))))) || (priv == VirtualUser)))
      if ((mIE && (pending_m != (zeros (n := 64)))) : Bool)
      then (pure (some (pending_m, Machine)))
      else
      (if ((sIE && (pending_s != (zeros (n := 64)))) : Bool)
      then (pure (some (pending_s, Supervisor)))
      else
      (if ((vsIE && (pending_vs != (zeros (n := 64)))) : Bool)
      then
        (let vs := (Mk_Minterrupts pending_vs)
        let translated :=
          (_update_Minterrupts_VSTI
            (_update_Minterrupts_STI
              (_update_Minterrupts_VSSI
                (_update_Minterrupts_SSI
                  (_update_Minterrupts_VSEI (_update_Minterrupts_SEI vs (_get_Minterrupts_VSEI vs))
                    0#1) (_get_Minterrupts_VSSI vs)) 0#1) (_get_Minterrupts_VSTI vs)) 0#1)
        (pure (some (translated, VirtualSupervisor))))
      else (pure none))))

def shouldWakeForInterrupt (_ : Unit) : SailM Bool := do
  (pure (((← (read_mip IncludePlatformInterrupts)) &&& (← readReg mie)) != (zeros (n := 64))))

def dispatchInterrupt (priv : Privilege) : SailM (Option (InterruptType × Privilege)) := do
  match (← (getPendingSet priv)) with
  | none => (pure none)
  | .some (ip, p) =>
    (match (findPendingInterrupt ip) with
    | none => (pure none)
    | .some i => (pure (some (i, p))))

def tval (excinfo : (Option (BitVec 64))) : (BitVec 64) :=
  match excinfo with
  | .some e => e
  | none => (zeros (n := 64))

/-- Type quantifiers: k_ex21465163_ : Bool -/
def track_trap (p : Privilege) (is_interrupt : Bool) (cause : (BitVec 6)) : SailM Unit := do
  (pure (long_csr_write_callback (← (csr_name_map_backwards "mstatus"))
      (← (csr_name_map_backwards "mstatush")) (← (read_mstatus ()))))
  let _ ← (( do
    match p with
    | .Machine =>
      (do
        (pure (csr_write_callback (← (csr_name_map_backwards "mcause")) (← readReg mcause)))
        (pure (csr_write_callback (← (csr_name_map_backwards "mtval")) (← readReg mtval)))
        (pure (csr_write_callback (← (csr_name_map_backwards "mepc")) (← readReg mepc)))
        if ((← (currentlyEnabled Ext_H)) : Bool)
        then
          (do
            (pure (csr_write_callback (← (csr_name_map_backwards "mtval2")) (← readReg mtval2)))
            (pure (csr_write_callback (← (csr_name_map_backwards "mtinst")) (← readReg mtinst))))
        else (pure ()))
    | .Supervisor =>
      (do
        (pure (csr_write_callback (← (csr_name_map_backwards "scause")) (← readReg scause)))
        (pure (csr_write_callback (← (csr_name_map_backwards "stval")) (← readReg stval)))
        (pure (csr_write_callback (← (csr_name_map_backwards "sepc")) (← readReg sepc)))
        if ((← (currentlyEnabled Ext_H)) : Bool)
        then
          (do
            (pure (csr_write_callback (← (csr_name_map_backwards "hstatus"))
                (Sail.BitVec.extractLsb (← readReg hstatus) (xlen -i 1) 0)))
            (pure (csr_write_callback (← (csr_name_map_backwards "htval")) (← readReg htval)))
            (pure (csr_write_callback (← (csr_name_map_backwards "htinst")) (← readReg htinst))))
        else (pure ()))
    | .User => (internal_error "sys/sys_control.sail" 219 "Invalid privilege level")
    | .VirtualUser => (internal_error "sys/sys_control.sail" 220 "Invalid privilege level")
    | .VirtualSupervisor =>
      (do
        (pure (csr_write_callback (← (csr_name_map_backwards "vscause")) (← readReg vscause)))
        (pure (csr_write_callback (← (csr_name_map_backwards "vstval")) (← readReg vstval)))
        (pure (csr_write_callback (← (csr_name_map_backwards "vsepc")) (← readReg vsepc)))
        (pure (csr_write_callback (← (csr_name_map_backwards "vsstatus"))
            (Sail.BitVec.extractLsb (← readReg vsstatus) (xlen -i 1) 0)))) ) : SailM Unit )
  (pure (trap_callback is_interrupt cause))

def xtval_exception_value (e : ExceptionType) (excinfo : (BitVec 64)) : (Option (BitVec 64)) :=
  if ((match e with
     | .E_Illegal_Instr () => illegal_instruction_writes_xtval
     | .E_Virtual_Instr () => virtual_instruction_writes_xtval
     | .E_Breakpoint .Brk_Software => software_breakpoint_writes_xtval
     | .E_Breakpoint .Brk_Hardware => hardware_breakpoint_writes_xtval
     | .E_Load_Addr_Align () => misaligned_load_writes_xtval
     | .E_Load_Access_Fault () => load_access_fault_writes_xtval
     | .E_Load_Page_Fault () => load_page_fault_writes_xtval
     | .E_Load_GPage_Fault () => load_guest_page_fault_writes_xtval
     | .E_SAMO_Addr_Align () => misaligned_samo_writes_xtval
     | .E_SAMO_Access_Fault () => samo_access_fault_writes_xtval
     | .E_SAMO_Page_Fault () => samo_page_fault_writes_xtval
     | .E_SAMO_GPage_Fault () => samo_guest_page_fault_writes_xtval
     | .E_Fetch_Addr_Align () => misaligned_fetch_writes_xtval
     | .E_Fetch_Access_Fault () => fetch_access_fault_writes_xtval
     | .E_Fetch_Page_Fault () => fetch_page_fault_writes_xtval
     | .E_Fetch_GPage_Fault () => fetch_guest_page_fault_writes_xtval
     | .E_Software_Check () => true
     | .E_Hardware_Error () => hardware_error_exception_writes_xtval
     | .E_U_EnvCall () => false
     | .E_S_EnvCall () => false
     | .E_VS_EnvCall () => false
     | .E_M_EnvCall () => false
     | .E_Extension _ => true
     | .E_Double_Trap () => true
     | .E_Reserved_14 () => reserved_exceptions_write_xtval
     | .E_Reserved_17 () => reserved_exceptions_write_xtval) : Bool)
  then (some excinfo)
  else none

def xtval_is_gva (e : ExceptionContext) : Bool :=
  (e.excinfo_is_gva && (is_some (xtval_exception_value e.trap e.excinfo)))

def trap_handler_inner (del_priv : Privilege) (c : TrapCause) (pc : (BitVec 64)) : SailM (BitVec 64) := do
  let is_interrupt := (trapCause_is_interrupt c)
  let cause := (trapCause_bits c)
  let (excinfo_is_gva, excinfo, excinfo2, excinst, ext) : (Bool × (Option xlenbits) × (Option xlenbits) × (Option xlenbits) × (Option ext_exception)) :=
    match c with
    | .Interrupt _ => (false, (some (zeros (n := 64))), none, none, none)
    | .Exception ctx =>
      ((xtval_is_gva ctx), (xtval_exception_value ctx.trap ctx.excinfo), ctx.excinfo2, ctx.excinst, ctx.ext)
  let _ ← (( do
    if (((get_config_print_exception ()) || (get_config_print_interrupt ())) : Bool)
    then
      (pure (print_endline
          (HAppend.hAppend "handling "
            (HAppend.hAppend (trapCause_to_str c)
              (HAppend.hAppend " at priv "
                (HAppend.hAppend (← (privLevel_to_str del_priv))
                  (HAppend.hAppend " | tval="
                    (HAppend.hAppend (BitVec.toFormatted (tval excinfo))
                      (HAppend.hAppend " | tval2="
                        (HAppend.hAppend (BitVec.toFormatted (tval excinfo2))
                          (HAppend.hAppend " | tinst=" (BitVec.toFormatted (tval excinst)))))))))))))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((hartSupports Ext_Zicfilp) : Bool)
    then (zicfilp_preserve_elp_on_trap del_priv)
    else (pure ()) ) : SailM Unit )
  (generate_trap_event c)
  let prev_priv ← do readReg cur_privilege
  (match_icount_triggers prev_priv (← (prevent_reentrance TA_Breakpoint prev_priv)))
  (clear_mcontrol6_matches ())
  let tvec ← (( do
    match del_priv with
    | .Machine =>
      (do
        writeReg mcause (Sail.BitVec.updateSubrange (← readReg mcause) (64 -i 1) (64 -i 1)
          (bool_to_bit is_interrupt))
        writeReg mcause (Sail.BitVec.updateSubrange (← readReg mcause) (64 -i 2) 0
          (zero_extend (m := (64 -i 1)) cause))
        writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 7 7
          (_get_Mstatus_MIE (← readReg mstatus)))
        writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 3 3 0#1)
        writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 12 11
          (privLevel_to_bits (← readReg cur_privilege)))
        writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 39 39
          (bool_to_bit (← (inVirtualPrivilege ()))))
        writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 38 38
          (bool_to_bit excinfo_is_gva))
        writeReg mtval (tval excinfo)
        writeReg mtval2 (tval excinfo2)
        writeReg mtinst (tval excinst)
        writeReg mepc pc
        writeReg cur_privilege del_priv
        let _ : Unit := (handle_trap_extension del_priv pc ext)
        let _ ← (( do
          if ((← (currentlyEnabled Ext_Sdtrig)) : Bool)
          then (tcontrol_trap_into_mmode ())
          else (pure ()) ) : SailM Unit )
        (track_trap del_priv is_interrupt cause)
        (prepare_trap_vector del_priv (← readReg mcause)))
    | .Supervisor =>
      (do
        sail_assert (← (currentlyEnabled Ext_S)) "no supervisor mode present for delegation"
        writeReg scause (Sail.BitVec.updateSubrange (← readReg scause) (64 -i 1) (64 -i 1)
          (bool_to_bit is_interrupt))
        writeReg scause (Sail.BitVec.updateSubrange (← readReg scause) (64 -i 2) 0
          (zero_extend (m := (64 -i 1)) cause))
        writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 5 5
          (_get_Mstatus_SIE (← readReg mstatus)))
        writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 1 1 0#1)
        writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 8 8
          (← (do
            match (← readReg cur_privilege) with
            | .User => (pure 0#1)
            | .VirtualUser => (pure 0#1)
            | .Supervisor => (pure 1#1)
            | .VirtualSupervisor => (pure 1#1)
            | .Machine =>
              (internal_error "sys/sys_control.sail" 339 "invalid privilege for s-mode trap"))))
        writeReg hstatus (Sail.BitVec.updateSubrange (← readReg hstatus) 7 7
          (bool_to_bit (← (inVirtualPrivilege ()))))
        writeReg hstatus (Sail.BitVec.updateSubrange (← readReg hstatus) 8 8
          (← (do
            if ((← (inVirtualPrivilege ())) : Bool)
            then (pure (_get_Mstatus_SPP (← readReg mstatus)))
            else (pure (_get_Hstatus_SPVP (← readReg hstatus))))))
        writeReg hstatus (Sail.BitVec.updateSubrange (← readReg hstatus) 6 6
          (bool_to_bit excinfo_is_gva))
        writeReg stval (tval excinfo)
        writeReg htval (tval excinfo2)
        writeReg htinst (tval excinst)
        writeReg sepc pc
        writeReg cur_privilege del_priv
        let _ : Unit := (handle_trap_extension del_priv pc ext)
        (track_trap del_priv is_interrupt cause)
        (prepare_trap_vector del_priv (← readReg scause)))
    | .User => (internal_error "sys/sys_control.sail" 359 "Invalid privilege level")
    | .VirtualUser => (internal_error "sys/sys_control.sail" 360 "Invalid privilege level")
    | .VirtualSupervisor =>
      (do
        sail_assert (← (currentlyEnabled Ext_H)) "no hypervisor-extended supervisor mode present for delegation"
        writeReg vscause (Sail.BitVec.updateSubrange (← readReg vscause) (64 -i 1) (64 -i 1)
          (bool_to_bit is_interrupt))
        writeReg vscause (Sail.BitVec.updateSubrange (← readReg vscause) (64 -i 2) 0
          (zero_extend (m := (64 -i 1)) cause))
        writeReg vsstatus (Sail.BitVec.updateSubrange (← readReg vsstatus) 5 5
          (_get_Mstatus_SIE (← readReg vsstatus)))
        writeReg vsstatus (Sail.BitVec.updateSubrange (← readReg vsstatus) 1 1 0#1)
        writeReg vsstatus (Sail.BitVec.updateSubrange (← readReg vsstatus) 8 8
          (← (do
            match (← readReg cur_privilege) with
            | .VirtualUser => (pure 0#1)
            | .VirtualSupervisor => (pure 1#1)
            | _ => (internal_error "sys/sys_control.sail" 372 "invalid privilege for vs-mode trap"))))
        writeReg vsepc pc
        writeReg vstval (tval excinfo)
        writeReg cur_privilege del_priv
        let _ : Unit := (handle_trap_extension del_priv pc ext)
        (track_trap del_priv is_interrupt cause)
        (prepare_trap_vector del_priv (← readReg vscause))) ) : SailM xlenbits )
  let _ ← (( do
    match c with
    | .Interrupt intr => (match_itrigger_triggers intr prev_priv del_priv)
    | .Exception ctx => (match_etrigger_triggers ctx.trap prev_priv del_priv) ) : SailM Unit )
  (pure tvec)

def machine_trap_set_mdt (_ : Unit) : SailM Unit := do
  if ((← (currentlyEnabled Ext_Smdbltrp)) : Bool)
  then
    (do
      if (((_get_Mstatus_MDT (← readReg mstatus)) == 0#1) : Bool)
      then
        (do
          let _ : Unit :=
            if (((get_config_print_exception ()) || (get_config_print_interrupt ())) : Bool)
            then (print_endline "setting mstatus[MDT] for Double Trap")
            else ()
          writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 42 42 1#1))
      else sail_assert false "unexpected trap taken in machine mode")
  else (pure ())

def double_trap_cause (c : TrapCause) : TrapCause :=
  let unexpected_cause :=
    (_update_Mcause_Cause
      (_update_Mcause_IsInterrupt (Mk_Mcause (zeros (n := 64)))
        (bool_to_bit (trapCause_is_interrupt c))) (zero_extend (m := (64 -i 1)) (trapCause_bits c)))
  (Exception
    (match c with
    | .Interrupt _ =>
      { trap := (E_Double_Trap ())
        excinfo_is_gva := false
        excinfo := (zeros (n := 64))
        excinfo2 := (some unexpected_cause)
        excinst := none
        excinst_offset := (zeros (n := 5))
        ext := none }
    | .Exception e =>
      { trap := (E_Double_Trap ())
        excinfo_is_gva := (xtval_is_gva e)
        excinfo := (tval (xtval_exception_value e.trap e.excinfo))
        excinfo2 := (some unexpected_cause)
        excinst := e.excinst
        excinst_offset := e.excinst_offset
        ext := e.ext }))

def trap_handler (del_priv : Privilege) (c : TrapCause) (pc : (BitVec 64)) : SailM (BitVec 64) := SailME.run do
  let _ ← (( do
    match del_priv with
    | .Machine => (machine_trap_set_mdt ())
    | .Supervisor =>
      (do
        if ((← (currentlyEnabled Ext_Ssdbltrp)) : Bool)
        then
          (do
            if (((_get_Mstatus_SDT (← readReg mstatus)) == 0#1) : Bool)
            then
              (do
                let _ : Unit :=
                  if (((get_config_print_exception ()) || (get_config_print_interrupt ())) : Bool)
                  then (print_endline "setting mstatus[SDT] for Double Trap")
                  else ()
                writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 24 24 1#1))
            else
              SailME.throw (← (do
                  (machine_trap_set_mdt ())
                  (trap_handler_inner Machine (double_trap_cause c) pc))))
        else (pure ()))
    | .VirtualSupervisor =>
      (do
        if ((←((currentlyEnabled Ext_Ssdbltrp) <&&> (do
             (pure ((_get_HEnvcfg_DTE (← (read_henvcfg ()))) == 1#1))))) : Bool)
        then
          (do
            if (((_get_Mstatus_SDT (← readReg vsstatus)) == 0#1) : Bool)
            then
              (do
                let _ : Unit :=
                  if (((get_config_print_exception ()) || (get_config_print_interrupt ())) : Bool)
                  then (print_endline "setting vsstatus[SDT] for Double Trap")
                  else ()
                writeReg vsstatus (Sail.BitVec.updateSubrange (← readReg vsstatus) 24 24 1#1))
            else
              SailME.throw (← (do
                  (machine_trap_set_mdt ())
                  (trap_handler_inner Machine (double_trap_cause c) pc))))
        else (pure ()))
    | .User => (pure ())
    | .VirtualUser => (pure ()) ) : SailME (BitVec 64) Unit )
  (trap_handler_inner del_priv c pc)

def exception_handler (cur_priv : Privilege) (exc_context : ExceptionContext) (pc : (BitVec 64)) : SailM (BitVec 64) := do
  let del_priv ← do (exception_delegatee exc_context.trap cur_priv)
  let _ ← (( do
    if ((get_config_print_exception ()) : Bool)
    then
      (pure (print_endline
          (HAppend.hAppend "trapping from "
            (HAppend.hAppend (← (privLevel_to_str cur_priv))
              (HAppend.hAppend " to "
                (HAppend.hAppend (← (privLevel_to_str del_priv))
                  (HAppend.hAppend " to handle " (exceptionType_to_str exc_context.trap))))))))
    else (pure ()) ) : SailM Unit )
  (trap_handler del_priv (Exception exc_context) pc)

def handle_exception (c : ExceptionContext) : SailM Unit := do
  (set_next_pc (← (exception_handler (← readReg cur_privilege) c (← readReg PC))))

def handle_interrupt (i : InterruptType) (del_priv : Privilege) : SailM Unit := do
  (set_next_pc (← (trap_handler del_priv (Interrupt i) (← readReg PC))))

def reset_misa (_ : Unit) : SailM Unit := do
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 0 0
    (bool_to_bit (hartSupports Ext_A)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 2 2
    (bool_to_bit (hartSupports Ext_C)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 1 1
    (bool_to_bit (hartSupports Ext_B)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 7 7
    (bool_to_bit (hartSupports Ext_H)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 12 12
    (bool_to_bit (hartSupports Ext_M)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 20 20
    (bool_to_bit (hartSupports Ext_U)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 18 18
    (bool_to_bit (hartSupports Ext_S)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 21 21
    (bool_to_bit (hartSupports Ext_V)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 4 4 (bool_to_bit base_E_enabled))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 8 8
    (Complement.complement (_get_Misa_E (← readReg misa))))
  let _ ← (( do
    if (((hartSupports Ext_F) && (hartSupports Ext_Zfinx)) : Bool)
    then (internal_error "sys/sys_control.sail" 524 "F and Zfinx cannot both be enabled!")
    else (pure ()) ) : SailM Unit )
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 5 5
    (bool_to_bit (hartSupports Ext_F)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 3 3
    (bool_to_bit (hartSupports Ext_D)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 23 23
    (bool_to_bit plat_has_non_standard_extensions))
  (pure (csr_write_callback (← (csr_name_map_backwards "misa")) (← readReg misa)))
  (update_csrs_for_misa ())

def set_pc_reset_address (addr : (BitVec 64)) : SailM Unit := do
  writeReg pc_reset_address (trunc (m := 64) addr)

def reset_sys (_ : Unit) : SailM Unit := do
  writeReg cur_privilege Machine
  (reset_misa ())
  writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 3 3 0#1)
  writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 17 17 0#1)
  let _ ← (( do
    if ((hartSupports Ext_Smdbltrp) : Bool)
    then writeReg mstatus (Sail.BitVec.updateSubrange (← readReg mstatus) 42 42 1#1)
    else (pure ()) ) : SailM Unit )
  (reset_tvecs ())
  (pure (long_csr_write_callback (← (csr_name_map_backwards "mstatus"))
      (← (csr_name_map_backwards "mstatush")) (← (read_mstatus ()))))
  (reset_mideleg ())
  (cancel_reservation ())
  writeReg PC (← readReg pc_reset_address)
  writeReg nextPC (← readReg pc_reset_address)
  writeReg mcause (zeros (n := 64))
  (pure (csr_write_callback (← (csr_name_map_backwards "mcause")) (← readReg mcause)))
  (reset_pmp ())
  writeReg mseccfg (Sail.BitVec.updateSubrange (← readReg mseccfg) 9 9
    (bool_to_bit (false : Bool)))
  writeReg mseccfg (Sail.BitVec.updateSubrange (← readReg mseccfg) 8 8
    (bool_to_bit (false : Bool)))
  let _ ← (( do
    if ((hartSupports Ext_Zicfilp) : Bool)
    then writeReg mseccfg (Sail.BitVec.updateSubrange (← readReg mseccfg) 10 10 0#1)
    else (pure ()) ) : SailM Unit )
  (reset_stateen ())
  writeReg vstart (zeros (n := 8))
  writeReg vl (zeros (n := (8 +i 1)))
  writeReg vcsr (Sail.BitVec.updateSubrange (← readReg vcsr) 2 1 0b00#2)
  writeReg vcsr (Sail.BitVec.updateSubrange (← readReg vcsr) 0 0 0#1)
  writeReg vtype (Sail.BitVec.updateSubrange (← readReg vtype) (64 -i 1) (64 -i 1) 1#1)
  writeReg vtype (Sail.BitVec.updateSubrange (← readReg vtype) (64 -i 2) 8
    (zeros (n := (64 -i 9))))
  writeReg vtype (Sail.BitVec.updateSubrange (← readReg vtype) 7 7 0#1)
  writeReg vtype (Sail.BitVec.updateSubrange (← readReg vtype) 6 6 0#1)
  writeReg vtype (Sail.BitVec.updateSubrange (← readReg vtype) 5 3 0b000#3)
  writeReg vtype (Sail.BitVec.updateSubrange (← readReg vtype) 2 0 0b000#3)

/-- Type quantifiers: k_t : Type -/
def MemoryOpResult_add_meta (r : (Result k_t (physaddr × ExceptionType))) (m : Unit) : (Result (k_t × Unit) (physaddr × ExceptionType)) :=
  match r with
  | .Ok v => (Ok (v, m))
  | .Err e => (Err e)

/-- Type quantifiers: k_t : Type -/
def MemoryOpResult_drop_meta (r : (Result (k_t × Unit) (physaddr × ExceptionType))) : (Result k_t (physaddr × ExceptionType)) :=
  match r with
  | .Ok (v, _m) => (Ok v)
  | .Err e => (Err e)

