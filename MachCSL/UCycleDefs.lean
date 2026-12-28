import MachCSL.UExecAluGpr

/-! Factor the generated V2 cycle at the dispatch, fetch, execution and
retirement boundaries. The equations below check the cuts against Sail,
including trigger checks, interrupt sampling and early returns. -/

namespace MachCSL

variable [platform : Board]

open Sail LeanRV64D LeanRV64D.Functions
open Register HartState Step ExecutionResult FetchResult ExceptionType Trig_Action MemoryTriggerPayload

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ucPrelude : SailM HartState := do
  update_mip ()
  writeReg minstret_increment (← should_inc_minstret (← readReg cur_privilege))
  readReg hart_state

noncomputable def ucBody (hs : HartState) : SailM Step :=
  match hs with
  | .HART_WAITING (wr, info) => run_hart_waiting 0 wr info false
  | .HART_ACTIVE () => run_hart_active 0

noncomputable def ucArm (step_val : Step) : SailM Unit := do
  match step_val with
  | .Step_Pending_Trigger pti =>
    (do
      let _ : Unit :=
        if ((get_config_print_trigger ()) : Bool)
        then
          (let (_, idx, _, _) := pti
          (print_endline (HAppend.hAppend "Handling trigger at index #" (Int.repr idx))))
        else ()
      (handle_pending_trigger pti))
  | .Step_Pending_Interrupt (intr, priv) =>
    (do
      let _ : Unit :=
        if ((get_config_print_instr ()) : Bool)
        then (print_bits "Handling interrupt: " (interruptType_bits_forwards intr))
        else ()
      (handle_interrupt intr priv))
  | .Step_Fetch_Trigger pti =>
    (do
      let _ : Unit :=
        if ((get_config_print_trigger ()) : Bool)
        then
          (let (_, idx, _, _) := pti
          (print_endline (HAppend.hAppend "Handling trigger at index #" (Int.repr idx))))
        else ()
      (fire_pending_before_triggers pti)
      (handle_pending_trigger pti))
  | .Step_Ext_Fetch_Failure e => (pure (ext_handle_fetch_check_error e))
  | .Step_Fetch_Failure e => (handle_exception e)
  | .Step_Waiting _ =>
    LeanRV64D.sail_assert (hart_is_waiting (← readReg hart_state)) "cannot be Waiting in a non-Wait state"
  | .Step_Execute (.Retire_Success (), instr_info) =>
    (do
      LeanRV64D.sail_assert (hart_is_active (← readReg hart_state)) "postlude/step.sail:315.39-315.40"
      (match_icount_triggers instr_info.fetch_privilege instr_info.fetch_trigger_reentrance))
  | .Step_Execute (.ExecuteAs _, _) =>
    (internal_error "postlude/step.sail" 321
      "Multiple chained ExecuteAs (only one redirection is supported).")
  | .Step_Execute (.Trap (priv, ctx, pc), instr_info) =>
    (do
      let ctx ← do (transform_exception_context ctx instr_info)
      (set_next_pc (← (exception_handler priv ctx pc))))
  | .Step_Execute (.Illegal_Instruction (), instr_info) =>
    (handle_exception
      (make_instr_exception_context (E_Illegal_Instr ())
        (zero_extend (m := 64) instr_info.instbits)))
  | .Step_Execute (.Virtual_Instruction (), instr_info) =>
    (handle_exception
      (make_instr_exception_context (E_Virtual_Instr ())
        (zero_extend (m := 64) instr_info.instbits)))
  | .Step_Execute (.Enter_Wait wr, instr_info) =>
    (do
      if ((wait_is_nop wr) : Bool)
      then
        (do
          LeanRV64D.sail_assert (hart_is_active (← readReg hart_state)) "postlude/step.sail:334.41-334.42"
          (match_icount_triggers instr_info.fetch_privilege instr_info.fetch_trigger_reentrance))
      else
        (do
          let _ ← (( do
            if ((get_config_print_instr ()) : Bool)
            then
              (pure (print_endline
                  (HAppend.hAppend "entering "
                    (HAppend.hAppend (wait_name_forwards wr)
                      (HAppend.hAppend " state at PC " (BitVec.toFormatted (← readReg PC)))))))
            else (pure ()) ) : SailM Unit )
          writeReg hart_state (HART_WAITING (wr, instr_info))))
  | .Step_Execute (.PendingTrigger pti, _) =>
    (do
      let _ : Unit :=
        if ((get_config_print_trigger ()) : Bool)
        then
          (let (_, idx, _, _) := pti
          (print_endline (HAppend.hAppend "Handling trigger at index #" (Int.repr idx))))
        else ()
      (fire_pending_before_triggers pti)
      (handle_pending_trigger pti))
  | .Step_Execute (.Ext_CSR_Check_Failure (), _) => (pure (ext_check_CSR_fail ()))
  | .Step_Execute (.Ext_ControlAddr_Check_Failure e, _) =>
    (pure (ext_handle_control_check_error e))
  | .Step_Execute (.Ext_DataAddr_Check_Failure e, _) => (pure (ext_handle_data_check_error e))
  | .Step_Execute (.Ext_XRET_Priv_Failure (), _) => (pure (ext_fail_xret_priv ()))

def ucRetired (step_val : Step) : Bool :=
  match step_val with
  | .Step_Execute (.Retire_Success (), _) => true
  | .Step_Execute (.Enter_Wait wr, _) => (if ((wait_is_nop wr) : Bool) then true else false)
  | _ => false

noncomputable def ucEpilogue (retired : Bool) : SailM Bool := do
  match (← readReg hart_state) with
  | .HART_WAITING _ => (pure true)
  | .HART_ACTIVE () =>
    (do
      (tick_pc ())
      let _ ← (( do
        if ((←((pure retired) <&&> (do
             readReg minstret_increment))) : Bool)
        then writeReg minstret (BitVec.addInt (← readReg minstret) 1)
        else (pure ()) ) : SailM Unit )
      (dispatch_events ())
      (clear_written_event_index ())
      (update_triggers ())
      let _ ← (( do
        if ((get_config_rvfi ()) : Bool)
        then
          writeReg rvfi_pc_data (Sail.BitVec.updateSubrange (← readReg rvfi_pc_data) 127 64
            (zero_extend (m := 64) (← (get_arch_pc ()))))
        else (pure ()) ) : SailM Unit )
      let _ : Unit := (ext_post_step_hook ())
      let _ : Unit :=
        if (retired : Bool)
        then (instret_callback ())
        else ()
      (pure false))

noncomputable def ucFinish (st : Step) : SailM Bool :=
  ucArm st >>= fun _ => ucEpilogue (ucRetired st)

theorem uc_tryStep_eq : try_step 0 false = ucPrelude >>= fun hs => ucBody hs >>= ucFinish := by
  unfold try_step ucPrelude ucBody ucFinish ucArm ucEpilogue ucRetired
  simp only [bind_assoc]
  rfl

noncomputable def ucDispatch : SailME Step (Privilege × Bool) := do
  let _ ← (( do
    match (← (find_highest_priority_pending_trigger (← readReg cur_privilege))) with
    | .some pti => SailME.throw ((Step_Pending_Trigger pti) : Step)
    | none => (pure ()) ) : SailME Step Unit )
  let _ ← (( do
    match (← (dispatchInterrupt (← readReg cur_privilege))) with
    | .some (intr, priv) => SailME.throw ((Step_Pending_Interrupt (intr, priv)) : Step)
    | none => (pure ()) ) : SailME Step Unit )
  let _ ← (( do
    match (← (match_memory_trigger_before (← readReg cur_privilege)
        (TriggerFetchAddr (← readReg PC)) (← (inVirtualPrivilege ())))) with
    | .some pti => SailME.throw ((Step_Fetch_Trigger pti) : Step)
    | none => (pure ()) ) : SailME Step Unit )
  let fetch_privilege ← do readReg cur_privilege
  let fetch_trigger_reentrance ← do (prevent_reentrance TA_Breakpoint fetch_privilege)
  pure (fetch_privilege, fetch_trigger_reentrance)

noncomputable def ucAfterFetch (fetch_privilege : Privilege) (fetch_trigger_reentrance : Bool)
    (fr : FetchResult) : SailME Step Step := do
  match (ext_fetch_hook fr) with
  | .F_Ext_Error e => (pure (Step_Ext_Fetch_Failure e))
  | .F_Error e => (pure (Step_Fetch_Failure e))
  | .F_RVC h =>
    (do
      let _ : Unit := (sail_instr_announce h)
      (pure (fetch_callback (← readReg PC) h))
      let _ ← (( do
        match (← (match_memory_trigger_before (← readReg cur_privilege)
            (TriggerFetchInstr ⟨2, ((← readReg PC), h, 2)⟩) (← (inVirtualPrivilege ())))) with
        | .some pti => SailME.throw ((Step_Fetch_Trigger pti) : Step)
        | none => (pure ()) ) : SailME Step Unit )
      let instbits : instbits := (zero_extend (m := 32) h)
      let fetched_instruction ← do (ext_decode_compressed h)
      let _ ← (( do
        if ((get_config_print_instr ()) : Bool)
        then
          (pure (print_log_instr
              (HAppend.hAppend "["
                (HAppend.hAppend (Int.repr (0 : Nat))
                  (HAppend.hAppend "] ["
                    (HAppend.hAppend (← (privLevel_to_str (← readReg cur_privilege)))
                      (HAppend.hAppend "]: "
                        (HAppend.hAppend (BitVec.toFormatted (← readReg PC))
                          (HAppend.hAppend " ("
                            (HAppend.hAppend (BitVec.toFormatted h)
                              (HAppend.hAppend ") " (← (instruction_to_str fetched_instruction)))))))))))
              (zero_extend (m := 64) (← readReg PC))))
        else (pure ()) ) : SailME Step Unit )
      if ((← (is_landing_pad_expected ())) : Bool)
      then
        (do
          let r ← do (trap (make_landing_pad_exception ()))
          let executed_instruction : (Option instruction) := none
          let instr_info :=
            { fetch_privilege := fetch_privilege
              fetch_trigger_reentrance := fetch_trigger_reentrance
              instbits := instbits
              fetched_instruction := fetched_instruction
              executed_instruction := executed_instruction
              compressed := true }
          (pure (Step_Execute (r, instr_info))))
      else
      (do
      if ((← (currentlyEnabled extension.Ext_Zca)) : Bool)
      then
        (do
          writeReg nextPC (BitVec.addInt (← readReg PC) 2)
          let (executed_instruction, result) ← (( do
            match (← (execute fetched_instruction)) with
            | .ExecuteAs other_inst => (pure ((some other_inst), (← (execute other_inst))))
            | result => (pure ((some fetched_instruction), result)) ) : SailME Step
            ((Option instruction) × ExecutionResult) )
          let instr_info :=
            { fetch_privilege := fetch_privilege
              fetch_trigger_reentrance := fetch_trigger_reentrance
              fetched_instruction := fetched_instruction
              executed_instruction := executed_instruction
              instbits := instbits
              compressed := true }
          (pure (Step_Execute (result, instr_info))))
      else
        (let executed_instruction : (Option instruction) := none
        let instr_info :=
          { fetch_privilege := fetch_privilege
            fetch_trigger_reentrance := fetch_trigger_reentrance
            fetched_instruction := fetched_instruction
            executed_instruction := executed_instruction
            instbits := instbits
            compressed := true }
        (pure (Step_Execute ((Illegal_Instruction ()), instr_info))))))
  | .F_Base w =>
    (do
      let _ : Unit := (sail_instr_announce w)
      (pure (fetch_callback (← readReg PC) w))
      let _ ← (( do
        match (← (match_memory_trigger_before (← readReg cur_privilege)
            (TriggerFetchInstr ⟨4, ((← readReg PC), w, 4)⟩) (← (inVirtualPrivilege ())))) with
        | .some pti => SailME.throw ((Step_Fetch_Trigger pti) : Step)
        | none => (pure ()) ) : SailME Step Unit )
      let instbits : instbits := (zero_extend (m := 32) w)
      let fetched_instruction ← do (ext_decode w)
      let _ ← (( do
        if ((get_config_print_instr ()) : Bool)
        then
          (pure (print_log_instr
              (HAppend.hAppend "["
                (HAppend.hAppend (Int.repr (0 : Nat))
                  (HAppend.hAppend "] ["
                    (HAppend.hAppend (← (privLevel_to_str (← readReg cur_privilege)))
                      (HAppend.hAppend "]: "
                        (HAppend.hAppend (BitVec.toFormatted (← readReg PC))
                          (HAppend.hAppend " ("
                            (HAppend.hAppend (BitVec.toFormatted w)
                              (HAppend.hAppend ") " (← (instruction_to_str fetched_instruction)))))))))))
              (zero_extend (m := 64) (← readReg PC))))
        else (pure ()) ) : SailME Step Unit )
      if (((← (is_landing_pad_expected ())) && (LeanRV64D.not (is_lpad_instruction fetched_instruction))) : Bool)
      then
        (do
          let r ← do (trap (make_landing_pad_exception ()))
          let executed_instruction : (Option instruction) := none
          let instr_info :=
            { fetch_privilege := fetch_privilege
              fetch_trigger_reentrance := fetch_trigger_reentrance
              fetched_instruction := fetched_instruction
              executed_instruction := executed_instruction
              instbits := instbits
              compressed := false }
          (pure (Step_Execute (r, instr_info))))
      else
        (do
          writeReg nextPC (BitVec.addInt (← readReg PC) 4)
          let (executed_instruction, result) ← (( do
            match (← (execute fetched_instruction)) with
            | .ExecuteAs other_inst => (pure ((some other_inst), (← (execute other_inst))))
            | result => (pure ((some fetched_instruction), result)) ) : SailME Step
            ((Option instruction) × ExecutionResult) )
          let instr_info :=
            { fetch_privilege := fetch_privilege
              fetch_trigger_reentrance := fetch_trigger_reentrance
              fetched_instruction := fetched_instruction
              executed_instruction := executed_instruction
              instbits := instbits
              compressed := false }
          (pure (Step_Execute (result, instr_info)))))

theorem uc_runHartActive_eq : run_hart_active 0 = SailME.run (do
    let (priv, reentrant) ← ucDispatch
    ucAfterFetch priv reentrant (← fetch ())) := by
  simp only [run_hart_active, ucDispatch, ucAfterFetch, bind_assoc, pure_bind]
  rfl

end MachCSL
