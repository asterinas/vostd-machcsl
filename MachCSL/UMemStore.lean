/-
Aligned user stores and store-conditionals

The V2 model translates and checks an SC before the ArchSem write.
The memory event tests the issuing hart's live reservation atomically.
The walker covers both possible responses with one oracle answer.
-/
import MachCSL.UMemAccess

namespace MachCSL

variable [platform : Board] [TorRam]

variable {mode : PagingMode}

open Sail
open Sail.ArchSem (InstructionEffect)
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions

/-- The value an aligned write stores is the instruction's data (the model
cuts it out of the full-width value). -/
theorem uma_store_data_eq {n : Nat} (data : BitVec (8 * n)) (h : 8 * n = 8 * n - 1 - 0 + 1) :
    BitVec.setWidth (8 * n) (Sail.BitVec.extractLsb data (8 * n - 1) 0) = data := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]
  rw [← h, Nat.mod_eq_of_lt data.isLt, Nat.mod_eq_of_lt data.isLt]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- An aligned store executes only the first iteration of the two-page loop. -/
theorem uma_vmem_write_of_translated (D : UFoot) (orc orc1 : UOrc) (s s1 : UWSt)
    (hp : UtrPins D s mode) (ht : TriggersOff D s) (va : BitVec 64) (w : Nat) (hw : umaW w)
    (hal : va.toNat % w = 0) (data : BitVec (8 * w)) (acc : MemoryAccessType mem_payload)
    (aq rl res : Bool) (hres : res = is_store_conditional acc) (r : Result Bool ExecutionResult)
    (hv : runRW D orc s (translate_and_write_value (.Virtaddr va) w data acc ummUser aq rl res) =
      some (r, s1, orc1)) :
    runRW D orc s (vmem_write_addr (.Virtaddr va) w data acc ummUser aq rl res) = some (r, s1, orc1) := by
  have hs := uma_split_al D orc s va w hw hal
  have hal' := is_aligned_vaddr_of va w hal
  have h0 := umaW_pos hw
  have pos : ((w : Int) >b 0) = true := by simp [h0]
  have hres' : (res == is_store_conditional acc) = true := by rw [hres, beq_self_eq_true]
  unfold vmem_write_addr
  simp only [hres', hal']
  sail_norm
  simp only [runRW_bind, utr_assert_true, utr_readReg D _ _ _ hp.dcp,
    Option.bind_some, hp.cp, ht.beforeMem, runRW_pure]
  sail_norm
  simp only [runRW_pure, Option.bind_some,
    show ummUser.eff_privilege = Privilege.User from rfl]
  sail_norm
  simp only [runRW_bind, hs, umm_vm_active hp, Option.bind_some, forIn, forIn', IntRange.forIn'_eq]
  rw [IntRange.loop_unfold]
  sail_norm
  simp only [pos, ite_true, runE_bind, run_liftM, runRW_bind, Option.bind_some, runRW_pure,
    umm_address hp]
  sail_norm
  simp only [runRW_bind]
  generalize hc : (true && (((0 : Int) >b 0) && !res)) = c
  have hf : (true && (((0 : Int) >b 0) && !res)) = false := by cases res <;> decide
  rw [hf] at hc
  subst c
  dsimp only [umm_ite_false]
  generalize he : (BitVec.setWidth (8 * (w : Int).toNat) (BitVec.extractLsb' 0 (((8 : Int) * (0 + ↑w) - 1).toNat + 1) data)) = v
  have eq : v = data := by
    subst v
    rcases hw with rfl | rfl | rfl | rfl <;> exact uma_store_data_eq data rfl
  clear he
  rw [eq]
  erw [hv]
  cases r with
  | Err e => rfl
  | Ok b =>
    simp only [Option.bind_some]
    sail_norm
    simp only [runRW_pure, Option.bind_some, bindCont_ok, runE_pure]
    rw [IntRange.loop_unfold]
    sail_norm
    have neg : ((w : Int) - ↑w >b 0) = false := by simp
    simp only [neg, umm_ite_false, runRW_bind, runRW_pure, Option.bind_some, runE_pure, bindCont_ok]
    rw [IntRange.loop_unfold]
    rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Translate and announce the access, then propagate its commit response. -/
theorem uma_vmem_write_addr_al (D : UFoot) (orc orc1 out : UOrc) (s s1 : UWSt) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (va : BitVec 64) (w : Nat) (hw : umaW w) (hal : va.toNat % w = 0) (data : BitVec (8 * w))
    (acc : MemoryAccessType mem_payload) (aq rl res : Bool) (hsc : is_store_conditional acc = res)
    (pa : BitVec 64) (b : Bool) (S : BitVec (8 * w) → UWSt)
    (htr : runRW D orc s (translateAddr (.Virtaddr va) acc .User) = some (.Ok (.Physaddr pa, .PBMT_PMA, ()), s1, orc1))
    (hea : runRW D orc1 s1 (mem_write_ea (.Physaddr pa) w .User acc .PBMT_PMA aq rl res) = some (.Ok (), s1, orc1))
    (hwv : ∀ d, runRW D orc1 s1 (mem_write_value (.Physaddr pa) w d .User acc .PBMT_PMA aq rl res) =
      some (.Ok b, S d, out)) :
    runRW D orc s (vmem_write_addr (.Virtaddr va) w data acc ummUser aq rl res) = some (.Ok b, S data, out) := by
  apply uma_vmem_write_of_translated D orc out s _ hp ht va w hw hal data acc aq rl res hsc.symm
  unfold translate_and_write_value
  simp only [show ummUser.eff_privilege = Privilege.User from rfl]
  rw [runRW_bind, htr, Option.bind_some]
  dsimp only [bits_of_physaddr, LeanRV64D.not]
  simp only [LeanRV64D.match_reservation, Bool.not_true, Bool.and_false, umm_ite_false, runRW_bind, hea, Option.bind_some, hwv]
  try rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- A translation fault preserves the supplied exception context. -/
theorem uma_vmem_write_addr_terr (D : UFoot) (hD : UmaTrapFoot D) (orc orc1 : UOrc) (s s1 : UWSt)
    (hp : UtrPins D s mode) (ht : TriggersOff D s) (va : BitVec 64) (w : Nat) (hw : umaW w) (hal : va.toNat % w = 0) (data : BitVec (8 * w))
    (acc : MemoryAccessType mem_payload) (aq rl res : Bool) (e : ExceptionContext) (hsc : is_store_conditional acc = res)
    (htr : runRW D orc s (translateAddr (.Virtaddr va) acc .User) = some (.Err (e, ()), s1, orc1)) :
    runRW D orc s (vmem_write_addr (.Virtaddr va) w data acc ummUser aq rl res) =
      some (.Err (.Trap (s1.file .cur_privilege, e, s1.file .PC)), s1, orc1) := by
  apply uma_vmem_write_of_translated D orc orc1 s _ hp ht va w hw hal data acc aq rl res hsc.symm
  simp only [translate_and_write_value, show ummUser.eff_privilege = Privilege.User from rfl,
    runRW_bind, runRW_pure, Option.bind_some, htr, trap, utr_readReg D _ _ _ hD.dcp, utr_readReg D _ _ _ hD.dpc]
  try rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A misaligned SC faults** (Rocq §3c): a store/AMO access fault at
`va`, before any access; nothing moves. -/
theorem uma_vmem_write_addr_sc_mis (D : UFoot) (hD : UmaTrapFoot D) (orc : UOrc) (s : UWSt) (va : BitVec 64)
    (w : Nat) (hw : umaW w) (hal : va.toNat % w ≠ 0) (data : BitVec (8 * w)) (aq rl aq' rl' : Bool) (ht : TriggersOff D s) :
    runRW D orc s (vmem_write_addr (.Virtaddr va) w data (.StoreConditional (aq, rl, .Data)) ummUser aq' rl' true) =
      some (.Err (umaTrap s (.E_SAMO_Access_Fault ()) va), s, orc) := by
  have hme := uma_memory_exception D orc s hD va (.E_SAMO_Access_Fault ())
  have hal' := not_is_aligned_vaddr_of va w (umaW_pos hw) hal
  unfold vmem_write_addr
  simp only [hal', is_store_conditional]
  sail_norm
  simp only [runRW_bind, utr_assert_true, utr_readReg D _ _ _ hD.dcp, Option.bind_some, ht.beforeMem, runRW_pure]
  sail_norm
  have hm : plat_misaligned_exception (.StoreConditional (aq, rl, .Data)) true = some .AccessFault := rfl
  simp only [runRW_pure, Option.bind_some, hm]
  sail_norm
  simp only [runRW_bind, hme, Option.bind_some]
  try rfl

/-! ## The composed arms -/

/-- Both SC outcomes after a successful translation and physical check. -/
theorem uma_vmem_write_addr_sc (D : UFoot) (orc orc1 : UOrc) (s s1 : UWSt) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (hp1 : UmaPhys D s1) (va : BitVec 64) (w : Nat) (hw : umaW w) (hal : va.toNat % w = 0) (hc : utrCanon va mode)
    (data : BitVec (8 * w)) (aq rl : Bool) (ppn : BitVec 44)
    (htr : runRW D orc s (utrTranslate s va (.StoreConditional (aq, rl, .Data)) mode) =
      some (.Ok (ppn, .PBMT_PMA, ()), s1, orc1))
    (hr : UmaRam (paOf ppn va) w)
    (ho : bmOwned s1.mm (paOf ppn va) w = true) :
    runRW D orc s (vmem_write_addr (.Virtaddr va) w data (.StoreConditional (aq, rl, .Data)) ummUser (aq && rl) rl true) =
      some (.Ok ((orc1 0).reg .reservation_valid),
        if (orc1 0).reg .reservation_valid then { s1 with mm := bmWrite s1.mm (paOf ppn va) w data, rv := false }
        else { s1 with rv := false },
        orc1.tail) :=
  uma_vmem_write_addr_al D orc orc1 orc1.tail s s1 hp ht va w hw hal data _ (aq && rl) rl true rfl
    (paOf ppn va) ((orc1 0).reg .reservation_valid)
    (fun d => if (orc1 0).reg .reservation_valid then { s1 with mm := bmWrite s1.mm (paOf ppn va) w d, rv := false }
      else { s1 with rv := false })
    (uma_translateAddr_ok D orc orc1 s s1 hp va _ rfl hc ppn htr)
    (uma_mem_write_ea_sc D orc1 s1 hp1 (paOf ppn va) w hw hr aq rl)
    (fun d => uma_mem_write_value_sc D orc1 s1 hp1 (paOf ppn va) w hw hr aq rl d ho)

end MachCSL
