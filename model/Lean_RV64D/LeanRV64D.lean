import LeanRV64D.LeanRV64D
import LeanRV64D.Option
import LeanRV64D.Flow
import LeanRV64D.Arith
import LeanRV64D.String
import LeanRV64D.Mapping
import LeanRV64D.Vector
import LeanRV64D.HexBits
import LeanRV64D.HexBitsSigned
import LeanRV64D.DecBits
import LeanRV64D.Common
import LeanRV64D.Nan
import LeanRV64D.Inf
import LeanRV64D.Sign
import LeanRV64D.Zero
import LeanRV64D.Normal
import LeanRV64D.Rounding
import LeanRV64D.ArithInternal
import LeanRV64D.Eq
import LeanRV64D.Ne
import LeanRV64D.Lt
import LeanRV64D.LtQuiet
import LeanRV64D.Le
import LeanRV64D.LeQuiet
import LeanRV64D.Gt
import LeanRV64D.GtQuiet
import LeanRV64D.Ge
import LeanRV64D.GeQuiet
import LeanRV64D.Classify
import LeanRV64D.Prelude
import LeanRV64D.Errors
import LeanRV64D.AextTypes
import LeanRV64D.CsrindTypes
import LeanRV64D.ZicbomTypes
import LeanRV64D.ZicbopTypes
import LeanRV64D.ZibiTypes
import LeanRV64D.PmTypes
import LeanRV64D.IsaVersion
import LeanRV64D.Xlen
import LeanRV64D.Flen
import LeanRV64D.Vlen
import LeanRV64D.MemAddrtype
import LeanRV64D.MemMetadata
import LeanRV64D.Arithmetic
import LeanRV64D.RangeUtil
import LeanRV64D.FloatClassify
import LeanRV64D.RvfiDii
import LeanRV64D.RvfiDiiV1
import LeanRV64D.RvfiDiiV2
import LeanRV64D.PlatformConfig
import LeanRV64D.Extensions
import LeanRV64D.TypesExt
import LeanRV64D.Types
import LeanRV64D.VmemTypes
import LeanRV64D.Result
import LeanRV64D.Common0
import LeanRV64D.ReadWriteV2
import LeanRV64D.PhysMemInterface
import LeanRV64D.MemTypeUtils
import LeanRV64D.Callbacks
import LeanRV64D.RegType
import LeanRV64D.Regs
import LeanRV64D.PcAccess
import LeanRV64D.SysRegs
import LeanRV64D.Events
import LeanRV64D.ExtRegs
import LeanRV64D.InterruptInterface
import LeanRV64D.InterruptRegs
import LeanRV64D.Counters
import LeanRV64D.AddrChecks
import LeanRV64D.SysExceptions
import LeanRV64D.SyncException
import LeanRV64D.PmpRegs
import LeanRV64D.PmpControl
import LeanRV64D.BaseTypes
import LeanRV64D.MextTypes
import LeanRV64D.BextTypes
import LeanRV64D.HextTypes
import LeanRV64D.StateenRegs
import LeanRV64D.FregType
import LeanRV64D.FdextRegs
import LeanRV64D.VextTypes
import LeanRV64D.VregType
import LeanRV64D.VextRegs
import LeanRV64D.VextControl
import LeanRV64D.TypesKext
import LeanRV64D.ZicsrTypes
import LeanRV64D.Smcntrpmf
import LeanRV64D.SdtrigBaseTypes
import LeanRV64D.SdtrigTypeUtils
import LeanRV64D.SdtrigConfigTypes
import LeanRV64D.SdtrigConfigUtils
import LeanRV64D.SdtrigPriority
import LeanRV64D.SdtrigTypes
import LeanRV64D.SdtrigConfig
import LeanRV64D.SdtrigRegs
import LeanRV64D.SdtrigControl
import LeanRV64D.ZawrsTypes
import LeanRV64D.ZicondTypes
import LeanRV64D.ZihintntlTypes
import LeanRV64D.ZilxTypes
import LeanRV64D.CfiTypes
import LeanRV64D.ZicfilpRegs
import LeanRV64D.StateenAccessChecks
import LeanRV64D.PmUtils
import LeanRV64D.SysControl
import LeanRV64D.SimpleInterruptGenerator
import LeanRV64D.Platform
import LeanRV64D.InterruptImplementation
import LeanRV64D.MemUtils
import LeanRV64D.SplitAccessUtils
import LeanRV64D.Pma
import LeanRV64D.Mem
import LeanRV64D.VmemPte
import LeanRV64D.VmemPtw
import LeanRV64D.Callbacks0
import LeanRV64D.VmemTlb
import LeanRV64D.Vmem
import LeanRV64D.InstsBegin
import LeanRV64D.VmemUtils
import LeanRV64D.ZicbopInsts
import LeanRV64D.ZicfilpInsts
import LeanRV64D.BaseInsts
import LeanRV64D.ZaamoInsts
import LeanRV64D.MextInsts
import LeanRV64D.ZbaInsts
import LeanRV64D.ZbbInsts
import LeanRV64D.ZbsInsts
import LeanRV64D.HextInsts
import LeanRV64D.FextInsts
import LeanRV64D.DextInsts
import LeanRV64D.ZfhInsts
import LeanRV64D.ZfaInsts
import LeanRV64D.ZkrControl
import LeanRV64D.ZbkbInsts
import LeanRV64D.ZicsrInsts
import LeanRV64D.ZawrsInsts
import LeanRV64D.ZicfissInsts
import LeanRV64D.ZicondInsts
import LeanRV64D.ZicbomInsts
import LeanRV64D.ZibiInsts
import LeanRV64D.ZilxInsts
import LeanRV64D.Ssqosid
import LeanRV64D.ZfbfminUtils
import LeanRV64D.InstsEnd
import LeanRV64D.CsrEnd
import LeanRV64D.StepCommon
import LeanRV64D.StepExt
import LeanRV64D.DecodeExt
import LeanRV64D.FetchRvfi
import LeanRV64D.Fetch
import LeanRV64D.TransformedInst
import LeanRV64D.Step
import LeanRV64D.ValidateConfig
import LeanRV64D.DeviceTree
import LeanRV64D.Model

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

def initialize_registers (_ : Unit) : Unit :=
  ()

def sail_model_init (x_0 : Unit) : SailM Unit := do
  writeReg fp_rounding_global fp_rounding_default
  writeReg misa (_update_Misa_MXL (Mk_Misa (zeros (n := 64))) (architecture_bits_forwards RV64))
  writeReg mstatus (let mxl := (architecture_bits_forwards RV64)
  (_update_Mstatus_UXL
    (_update_Mstatus_SXL (Mk_Mstatus (zeros (n := 64)))
      (if (((xlen != 32) && (hartSupports Ext_S)) : Bool)
      then mxl
      else (zeros (n := 2))))
    (if (((xlen != 32) && (hartSupports Ext_U)) : Bool)
    then mxl
    else (zeros (n := 2)))))
  writeReg vsstatus (_update_Mstatus_UXL (Mk_Mstatus (zeros (n := 64)))
    (architecture_bits_forwards RV64))
  writeReg hstateen0 (Mk_Hstateen0 (zeros (n := 64)))
  writeReg hstateen1 (Mk_Hstateen1 (zeros (n := 64)))
  writeReg hstateen2 (Mk_Hstateen2 (zeros (n := 64)))
  writeReg hstateen3 (Mk_Hstateen3 (zeros (n := 64)))
  writeReg mstateen1 (Mk_Mstateen1 (zeros (n := 64)))
  writeReg mstateen2 (Mk_Mstateen2 (zeros (n := 64)))
  writeReg mstateen3 (Mk_Mstateen3 (zeros (n := 64)))
  writeReg mstateen0 (Mk_Mstateen0 (zeros (n := 64)))
  writeReg sstateen0 (Mk_Sstateen0 (zeros (n := 32)))
  writeReg sstateen1 (Mk_Sstateen1 (zeros (n := 32)))
  writeReg sstateen2 (Mk_Sstateen2 (zeros (n := 32)))
  writeReg sstateen3 (Mk_Sstateen3 (zeros (n := 32)))
  writeReg senvcfg (← (legalize_senvcfg (Mk_SEnvcfg (zeros (n := 64))) (zeros (n := 64))))
  writeReg mseccfg (← (legalize_mseccfg (Mk_Seccfg (zeros (n := 64))) (zeros (n := 64))))
  writeReg menvcfg (← (legalize_menvcfg (Mk_MEnvcfg (zeros (n := 64))) (zeros (n := 64))))
  writeReg henvcfg (← (legalize_henvcfg (Mk_HEnvcfg (zeros (n := 64))) (zeros (n := 64))))
  writeReg hstatus (_update_Hstatus_VSXL (Mk_Hstatus (zeros (n := 64)))
    (architecture_bits_forwards RV64))
  writeReg mcountinhibit (Mk_Counterin (zeros (n := 32)))
  writeReg mvendorid (← (to_bits_checked (l := 32) (0 : Int)))
  writeReg mimpid (← (to_bits_checked (l := 64) (0 : Int)))
  writeReg marchid (← (to_bits_checked (l := 64) (0 : Int)))
  writeReg mhartid (← (to_bits_checked (l := 64) (0 : Int)))
  writeReg mconfigptr (zeros (n := 64))
  writeReg hgeie (zeros (n := 64))
  writeReg sig_hgeip (zeros (n := 64))
  writeReg sig_meip 0#1
  writeReg sig_seip 0#1
  writeReg sig_ssip 0#1
  writeReg msip (zeros (n := 32))
  writeReg sig_msip 0#1
  writeReg written_event_index none
  writeReg triggers (vectorInit trig_reset_val)
  writeReg tinfos (vectorInit (Mk_TInfo (zeros (n := 64))))
  writeReg tselect (zeros (n := 64))
  writeReg written_trigger_index none
  writeReg tcontrol (Mk_TControl (zeros (n := 64)))
  writeReg scontext (Mk_SContext (zeros (n := 64)))
  writeReg mcontext (Mk_MContext (zeros (n := 64)))
  writeReg pc_reset_address (zeros (n := 64))
  writeReg htif_tohost_base none
  writeReg htif_tohost (zeros (n := 64))
  writeReg htif_done false
  writeReg htif_exit_code (zeros (n := 64))
  writeReg htif_cmd_write (zeros (n := 1))
  writeReg htif_payload_writes (zeros (n := 4))
  writeReg pma_regions [{ base := 
                            0b0000000000000000000000000000000000000000000000000001000000000000#64
                          size := 
                            0b0000000000000000000000000000000000000000000000000001000000000000#64
                          attributes := 
                            { mem_type := IOMemory
                              cacheable := true
                              coherent := false
                              executable := false
                              readable := true
                              writable := false
                              read_idempotent := true
                              write_idempotent := true
                              misaligned_exceptions := 
                                { load_store := none
                                  vector := none
                                  amo := AccessFault
                                  lrsc := AccessFault }
                              atomic_support := AMONone
                              reservability := RsrvNone
                              supports_cbo_zero := false
                              supports_pte_read := false
                              supports_pte_write := false
                              misaligned_atomicity_granule_size_exp := 0
                              vector_misaligned_atomicity_granule_size_exp := 0 }
                          include_in_device_tree := false }, { base := 
                                                                 0b0000000000000000000000000000000000000010000000000000000000000000#64
                                                               size := 
                                                                 0b0000000000000000000000000000000000010000000000000000000000000000#64
                                                               attributes := 
                                                                 { mem_type := IOMemory
                                                                   cacheable := false
                                                                   coherent := true
                                                                   executable := false
                                                                   readable := true
                                                                   writable := true
                                                                   read_idempotent := false
                                                                   write_idempotent := false
                                                                   misaligned_exceptions := 
                                                                     { load_store := none
                                                                       vector := none
                                                                       amo := AccessFault
                                                                       lrsc := AccessFault }
                                                                   atomic_support := AMONone
                                                                   reservability := RsrvNone
                                                                   supports_cbo_zero := false
                                                                   supports_pte_read := false
                                                                   supports_pte_write := false
                                                                   misaligned_atomicity_granule_size_exp := 
                                                                     0
                                                                   vector_misaligned_atomicity_granule_size_exp := 
                                                                     0 }
                                                               include_in_device_tree := false }, { base := 
                                                                                                      0b0000000000000000000000000000000010000000000000000000000000000000#64
                                                                                                    size := 
                                                                                                      0b0000000000000000000000000000000000001000000000000000000000000000#64
                                                                                                    attributes := 
                                                                                                      { mem_type := 
                                                                                                          MainMemory
                                                                                                        cacheable := 
                                                                                                          true
                                                                                                        coherent := 
                                                                                                          true
                                                                                                        executable := 
                                                                                                          true
                                                                                                        readable := 
                                                                                                          true
                                                                                                        writable := 
                                                                                                          true
                                                                                                        read_idempotent := 
                                                                                                          true
                                                                                                        write_idempotent := 
                                                                                                          true
                                                                                                        misaligned_exceptions := 
                                                                                                          { load_store := 
                                                                                                              none
                                                                                                            vector := 
                                                                                                              none
                                                                                                            amo := 
                                                                                                              AccessFault
                                                                                                            lrsc := 
                                                                                                              AccessFault }
                                                                                                        atomic_support := 
                                                                                                          AMOCASQ
                                                                                                        reservability := 
                                                                                                          RsrvEventual
                                                                                                        supports_cbo_zero := 
                                                                                                          true
                                                                                                        supports_pte_read := 
                                                                                                          true
                                                                                                        supports_pte_write := 
                                                                                                          true
                                                                                                        misaligned_atomicity_granule_size_exp := 
                                                                                                          4
                                                                                                        vector_misaligned_atomicity_granule_size_exp := 
                                                                                                          4 }
                                                                                                    include_in_device_tree := 
                                                                                                      true }]
  writeReg tlb (vectorInit none)
  writeReg ssp (zeros (n := 64))
  writeReg hart_state (HART_ACTIVE ())
  (pure (initialize_registers ()))

end LeanRV64D.Functions
