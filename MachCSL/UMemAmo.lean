/-
User-mode atomic instructions in the V2 walker

The address comes from the base register. The model tests memory triggers,
translates the address, checks write access, then issues an exclusive read.
A successful operation writes the result and clears the reservation. A failed
AMOCAS comparison leaves the reservation taken and returns the loaded value
to the register or register pair.

V2 sets `plat_misaligned_access.amo = none`. Translation can therefore fault
even for a misaligned address. The subsequent physical access check rejects
a misaligned AMO crossing the RAM atomicity granule. `umo_amo_misaligned`
proves the trap for a rejected announcement. `UMemAmoPhys` proves the grant
for aligned accesses and characterizes the granule check.

`ht` discharges the trigger check at entry. The physical and register writes
preserve the trigger file, so `ht1` also discharges the check at retirement.
-/
import MachCSL.UMemAmoBase
import MachCSL.UMemAccess

namespace MachCSL

variable [platform : Board] [TorRam]

variable {mode : PagingMode}

open Sail
open Sail.ArchSem (InstructionEffect)
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions

theorem umoRv_file (s : UWSt) : (umoRv s).file = s.file := rfl

/-- The front with the model's zero offset. -/
theorem umo_gtda_zero {D : UFoot} (hD : UmoFoot D) (orc : UOrc) (s : UWSt) (hU : UxcCfg s) (hp : UtrPins D s mode)
    (i : BitVec 5) (acc : MemoryAccessType mem_payload) (w : Nat) :
    runRW D orc s (get_transformed_data_addr (.Regidx i) (zeros (n := 64)) acc ummUser w) =
      some (.Ext_DataAddr_OK (.Virtaddr (uxaXget s.file i)), s, orc) := by
  rw [umo_gtda hD orc s hU hp i _ acc w]
  simp [zeros]

section
variable {D : UFoot}

theorem TriggersOff.uxaWr {D : UFoot} {s : UWSt} (h : TriggersOff D s)
    (i : BitVec 5) (v : BitVec 64) : TriggersOff D (MachCSL.uxaWr s i v) :=
  ⟨h.readable, (uxaWr_file_other _ _ _ .triggers (by decide)).trans h.disabled⟩

theorem TriggersOff.umoWrPair {D : UFoot} {s : UWSt} (h : TriggersOff D s)
    (i : BitVec 5) (v : BitVec (64 * 2)) : TriggersOff D (MachCSL.umoWrPair s i v) := by
  unfold MachCSL.umoWrPair
  split
  · exact h
  · exact (h.uxaWr _ _).uxaWr _ _

theorem TriggersOff.umoSt {D : UFoot} {s : UWSt} (h : TriggersOff D s)
    (pa : BitVec 64) (w : Nat) (x : BitVec (8 * w)) : TriggersOff D (MachCSL.umoSt s pa w x) :=
  ⟨h.readable, h.disabled⟩

theorem TriggersOff.umoRv {D : UFoot} {s : UWSt} (h : TriggersOff D s) :
    TriggersOff D (MachCSL.umoRv s) := ⟨h.readable, h.disabled⟩

set_option hygiene false in
macro "umo_front" : tactic => `(tactic| (
  have hm : ∀ op : amoop, plat_misaligned_exception (umoAcc op aq rl) false = none := fun _ => rfl
  simp only [umoAcc] at hm
  simp only [zeros, BitVec.zero_eq, umoAcc] at hga
  rw [execute, execute_AMO]
  simp only [hm, ite_self]
  sail_norm
  simp only [runRW_bind, hW, utr_assert_true, runRW_pure, Option.bind_some, umo_default_info hD orc s hU hp, hga]
  sail_norm
  try simp only [runRW_bind, runRW_pure, Option.bind_some, runE_pure, bindCont_ok,
    utr_readReg D _ _ _ hp.dcp, ht.beforeMem]
  try sail_norm
  simp only [runRW_bind, runRW_pure, Option.bind_some, runE_pure, bindCont_ok,
    utr_readReg D _ _ _ hp.dcp, ht.beforeMem]
  sail_norm))

/-! ## §1 The fault arms (every width) -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A misaligned AMO**. The V2 platform uses `plat_misaligned_access.amo = none`.
Translation therefore precedes the PMA/PMP rejection. For an announcement
fault at the translated address the trap retains the original virtual
address, and there is no exclusive read or write after translation. -/
theorem umo_amo_misaligned (hD : UmoFoot D) (orc : UOrc) (s : UWSt) (hU : UxcCfg s) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (op : amoop) (aq rl : Bool) (i2 i1 rd : BitVec 5) (w : Nat) (hw : umoW w ∨ w = 16)
    (hal : is_aligned_vaddr (.Virtaddr (uxaXget s.file i1)) w = false)
    (pa : BitVec 64) (pbmt : page_based_mem_type) (s1 : UWSt) (orc1 : UOrc)
    (hp1 : UtrPins D s1 mode)
    (htr : runRW D orc s (translateAddr (.Virtaddr (uxaXget s.file i1)) (umoAcc op aq rl) .User) =
      some (.Ok (.Physaddr pa, pbmt, ()), s1, orc1))
    (hea : runRW D orc1 s1 (mem_write_ea (.Physaddr pa) w .User (umoAcc op aq rl) pbmt (aq && rl) rl true) =
      some (.Err (.Physaddr pa, .E_SAMO_Access_Fault ()), s1, orc1)) :
    runRW D orc s (execute (.AMO (op, aq, rl, .Regidx i2, .Regidx i1, w, .Regidx rd))) =
      some (umaTrap s1 (.E_SAMO_Access_Fault ()) (uxaXget s.file i1), s1, orc1) := by
  have hga := umo_gtda_zero hD orc s hU hp i1 (umoAcc op aq rl) w
  have hW : (w ≤b (↑Functions.xlen_bytes * (2 : Int)).toNat) = true := by
    rcases hw with (rfl | rfl | rfl | rfl) | rfl <;> decide
  umo_front
  simp only [umoAcc] at htr hea
  simp only [runRW_bind, Option.bind_some, show ummUser.eff_privilege = Privilege.User from rfl,
    htr]
  try sail_norm
  simp only [runRW_pure, Option.bind_some]
  sail_norm
  simp only [runRW_bind, exception_vaddr,
    show ummUser.eff_privilege = Privilege.User from rfl]
  try sail_norm
  try simp only [runRW_bind, runRW_pure, Option.bind_some, utr_assert_true,
    umm_vm_active hp1, BitVec.sub_self, BitVec.add_zero]
  try sail_norm
  rw [hea]
  simp only [Option.bind_some]
  sail_norm
  simp only [runRW_bind, runRW_pure,
    BitVec.sub_self, BitVec.add_zero]
  try sail_norm
  have hpa : (physaddr.Physaddr pa == physaddr.Physaddr pa) = true := by
    change (pa == pa) = true
    simp
  simp only [hpa, utr_assert_true, runRW_pure, Option.bind_some, umm_vm_active hp1, ite_true]
  try sail_norm
  simp only [Option.bind_some, uma_memory_exception D orc1 s1 ⟨hp1.dcp, hD.ctl.pc⟩]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- A translation fault retains the supplied exception context, privilege and PC. -/
theorem umo_amo_tfault (hD : UmoFoot D) (orc : UOrc) (s : UWSt) (hU : UxcCfg s) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (op : amoop) (aq rl : Bool) (i2 i1 rd : BitVec 5) (w : Nat) (hw : umoW w ∨ w = 16)
    (e : ExceptionContext) (s1 : UWSt) (orc1 : UOrc)
    (htr : runRW D orc s (translateAddr (.Virtaddr (uxaXget s.file i1)) (umoAcc op aq rl) .User) =
      some (.Err (e, ()), s1, orc1)) :
    runRW D orc s (execute (.AMO (op, aq, rl, .Regidx i2, .Regidx i1, w, .Regidx rd))) =
      some (.Trap (s1.file .cur_privilege, e, s1.file .PC),
        s1, orc1) := by
  have hga := umo_gtda_zero hD orc s hU hp i1 (umoAcc op aq rl) w
  have hpc := hD.ctl.pc
  have hpr := hD.ctl.priv
  have hW : (w ≤b (↑Functions.xlen_bytes * (2 : Int)).toNat) = true := by
    rcases hw with (rfl | rfl | rfl | rfl) | rfl <;> decide
  umo_front
  simp only [umoAcc] at htr
  simp only [runRW_bind, Option.bind_some, show ummUser.eff_privilege = Privilege.User from rfl,
    htr, trap]
  try sail_norm
  try simp only [runRW_bind, runRW_pure, Option.bind_some,
    utr_readReg D _ _ _ hpr, utr_readReg D _ _ _ hpc]
  try rfl

set_option hygiene false in
macro "umo_load" : tactic => `(tactic| (
  umo_front
  simp only [umoAcc] at htr hea hrd
  simp only [runRW_bind, runRW_pure, Option.bind_some, show ummUser.eff_privilege = Privilege.User from rfl,
    htr]
  sail_norm
  simp only [runRW_bind, runRW_pure, Option.bind_some, hea, hrd]
  sail_norm
  simp only [runRW_bind, runRW_pure, Option.bind_some, hrd, hx, hw8, umoRv_file]
  try sail_norm
  try simp only [runRW_bind, runRW_pure, Option.bind_some, hx, hw8, umoRv_file]
  try sail_norm
  rw [hea]
  simp only [Option.bind_some]
  sail_norm
  simp only [runRW_bind, runRW_pure, Option.bind_some, hrd, hx, hw8, umoRv_file]
  try sail_norm
  try simp only [runRW_bind, runRW_pure, Option.bind_some, hrd, hx, hw8, umoRv_file]
  try sail_norm))

set_option hygiene false in
/-- Finish the atomic operation, including the post-access trigger. -/
macro "umo_finish" : tactic => `(tactic| (
  repeat first
    | simp only [runRW_bind, runRW_pure, Option.bind_some, hwx, utr_readReg D _ _ _ hp.dcp, ha,
        bindCont_ok, escape_ok]
    | sail_norm))

/-! ## §2 The scalar AMOs (widths 1, 2, 4, 8) -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **An AMO other than `AMOCAS`, on a translated page** (Rocq
`mem_exec_amo_k`, the retire arm): the exclusive read of `loaded`, the
exclusive store of `op x[rs2] loaded`, `rd := sext loaded`. -/
theorem umo_amo_ok (hD : UmoFoot D) (orc : UOrc) (s : UWSt) (hU : UxcCfg s) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (op : amoop) (aq rl : Bool) (i2 i1 rd : BitVec 5) (hop : (op == .AMOCAS) = false)
    (w : Nat) (hw : umoW w)
    (hal : is_aligned_vaddr (.Virtaddr (uxaXget s.file i1)) w = true)
    (pa : BitVec 64) (pbmt : page_based_mem_type) (s1 : UWSt) (orc1 : UOrc) (ht1 : TriggersOff D s1)
    (htr : runRW D orc s (translateAddr (.Virtaddr (uxaXget s.file i1)) (umoAcc op aq rl) .User) =
      some (.Ok (.Physaddr pa, pbmt, ()), s1, orc1))
    (hea : runRW D orc1 s1 (mem_write_ea (.Physaddr pa) w .User (umoAcc op aq rl) pbmt (aq && rl) rl true) =
      some (.Ok (), s1, orc1))
    (v : BitVec (8 * w))
    (hrd : runRW D orc1 s1 (mem_read (umoAcc op aq rl) pbmt .User (.Physaddr pa) w aq (aq && rl) true) =
      some (.Ok v, umoRv s1, orc1))
    (hwr : ∀ x : BitVec (8 * w), runRW D orc1 (umoRv s1)
      (mem_write_value (.Physaddr pa) w x .User (umoAcc op aq rl) pbmt (aq && rl) rl true) =
      some (.Ok true, umoSt s1 pa w x, orc1)) :
    runRW D orc s (execute (.AMO (op, aq, rl, .Regidx i2, .Regidx i1, w, .Regidx rd))) =
      some (RETIRE_SUCCESS,
        uxaWr (umoSt s1 pa w (umoNew op (BitVec.setWidth (8 * w) (uxaXget s1.file i2)) v)) rd
          (BitVec.signExtend 64 v), orc1) := by
  have hga := umo_gtda_zero hD orc s hU hp i1 (umoAcc op aq rl) w
  have hx := uxa_rX hD.ctl.alu
  have hwx := uxa_wX hD.ctl.alu
  have hW : (w ≤b (↑Functions.xlen_bytes * (2 : Int)).toNat) = true := by
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have hw8 : (w ≤b Functions.xlen_bytes) = true := by
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  umo_load
  simp only [runRW_bind, hx, Option.bind_some, hop, umoRv_file]
  sail_norm
  simp only [umoAcc] at hwr
  simp only [Option.bind_some, runRW_pure]
  try sail_norm
  try simp only [runRW_bind, hwr, Option.bind_some]
  try sail_norm

  have ha := fun x val => ((ht1.umoSt pa w x).uxaWr rd val).afterMem
  umo_finish
  erw [BitVec.signExtend_eq]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`AMOCAS.B/H/W/D`, the comparison succeeding** (`loaded = x[rd]`): the
exclusive store of `x[rs2]`, `rd := sext loaded`. -/
theorem umo_amocas_ok (hD : UmoFoot D) (orc : UOrc) (s : UWSt) (hU : UxcCfg s) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (aq rl : Bool) (i2 i1 rd : BitVec 5) (w : Nat) (hw : umoW w)
    (hal : is_aligned_vaddr (.Virtaddr (uxaXget s.file i1)) w = true)
    (pa : BitVec 64) (pbmt : page_based_mem_type) (s1 : UWSt) (orc1 : UOrc) (ht1 : TriggersOff D s1)
    (htr : runRW D orc s (translateAddr (.Virtaddr (uxaXget s.file i1)) (umoAcc .AMOCAS aq rl) .User) =
      some (.Ok (.Physaddr pa, pbmt, ()), s1, orc1))
    (hea : runRW D orc1 s1 (mem_write_ea (.Physaddr pa) w .User (umoAcc .AMOCAS aq rl) pbmt (aq && rl) rl true) =
      some (.Ok (), s1, orc1))
    (v : BitVec (8 * w))
    (hrd : runRW D orc1 s1 (mem_read (umoAcc .AMOCAS aq rl) pbmt .User (.Physaddr pa) w aq (aq && rl) true) =
      some (.Ok v, umoRv s1, orc1))
    (hc : v = BitVec.setWidth (8 * w) (uxaXget s1.file rd))
    (hwr : ∀ x : BitVec (8 * w), runRW D orc1 (umoRv s1)
      (mem_write_value (.Physaddr pa) w x .User (umoAcc .AMOCAS aq rl) pbmt (aq && rl) rl true) =
      some (.Ok true, umoSt s1 pa w x, orc1)) :
    runRW D orc s (execute (.AMO (.AMOCAS, aq, rl, .Regidx i2, .Regidx i1, w, .Regidx rd))) =
      some (RETIRE_SUCCESS,
        uxaWr (umoSt s1 pa w (BitVec.setWidth (8 * w) (uxaXget s1.file i2))) rd (BitVec.signExtend 64 v),
          orc1) := by
  have hga := umo_gtda_zero hD orc s hU hp i1 (umoAcc .AMOCAS aq rl) w
  have hx := uxa_rX hD.ctl.alu
  have hwx := uxa_wX hD.ctl.alu
  have hW : (w ≤b (↑Functions.xlen_bytes * (2 : Int)).toNat) = true := by
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have hw8 : (w ≤b Functions.xlen_bytes) = true := by
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  simp only [umoAcc] at hwr
  have ha := fun x val => ((ht1.umoSt pa w x).uxaWr rd val).afterMem
  have hcmp : (v != BitVec.truncate ((8 : Int) * ↑w).toNat (uxaXget s1.file rd)) = false := by subst v; exact bne_self_eq_false _
  umo_load
  simp only [runRW_bind, hx, Option.bind_some, umoRv_file]
  try sail_norm
  repeat first
    | simp only [runRW_bind, Option.bind_some, runRW_pure, trunc, Sail.BitVec.truncate,
        hcmp, hwr]
    | sail_norm
  try umo_finish
  repeat erw [BitVec.signExtend_eq]
  try rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`AMOCAS.B/H/W/D`, the comparison failing** (`loaded ≠ x[rd]`): no
store; `rd := sext loaded`; the reservation the exclusive read took stays
(`umoRv s1`). -/
theorem umo_amocas_fail (hD : UmoFoot D) (orc : UOrc) (s : UWSt) (hU : UxcCfg s) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (aq rl : Bool) (i2 i1 rd : BitVec 5) (w : Nat) (hw : umoW w)
    (hal : is_aligned_vaddr (.Virtaddr (uxaXget s.file i1)) w = true)
    (pa : BitVec 64) (pbmt : page_based_mem_type) (s1 : UWSt) (orc1 : UOrc) (ht1 : TriggersOff D s1)
    (htr : runRW D orc s (translateAddr (.Virtaddr (uxaXget s.file i1)) (umoAcc .AMOCAS aq rl) .User) =
      some (.Ok (.Physaddr pa, pbmt, ()), s1, orc1))
    (hea : runRW D orc1 s1 (mem_write_ea (.Physaddr pa) w .User (umoAcc .AMOCAS aq rl) pbmt (aq && rl) rl true) =
      some (.Ok (), s1, orc1))
    (v : BitVec (8 * w))
    (hrd : runRW D orc1 s1 (mem_read (umoAcc .AMOCAS aq rl) pbmt .User (.Physaddr pa) w aq (aq && rl) true) =
      some (.Ok v, umoRv s1, orc1))
    (hc : v ≠ BitVec.setWidth (8 * w) (uxaXget s1.file rd)) :
    runRW D orc s (execute (.AMO (.AMOCAS, aq, rl, .Regidx i2, .Regidx i1, w, .Regidx rd))) =
      some (RETIRE_SUCCESS, uxaWr (umoRv s1) rd (BitVec.signExtend 64 v), orc1) := by
  have hga := umo_gtda_zero hD orc s hU hp i1 (umoAcc .AMOCAS aq rl) w
  have hx := uxa_rX hD.ctl.alu
  have hwx := uxa_wX hD.ctl.alu
  have hW : (w ≤b (↑Functions.xlen_bytes * (2 : Int)).toNat) = true := by
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have hw8 : (w ≤b Functions.xlen_bytes) = true := by
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have ha := fun val => (ht1.umoRv.uxaWr rd val).afterMem
  have hcmp : (v != BitVec.truncate ((8 : Int) * ↑w).toNat (uxaXget s1.file rd)) = true := by rw [bne_iff_ne]; exact hc
  umo_load
  simp only [runRW_bind, hx, Option.bind_some, umoRv_file]
  try sail_norm
  repeat first
    | simp only [runRW_bind, runRW_pure, trunc, Sail.BitVec.truncate,
        hcmp]
    | sail_norm
  try umo_finish
  repeat erw [BitVec.signExtend_eq]
  try rfl

/-! ## §3 `AMOCAS.Q` (width 16, the register pairs) -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`AMOCAS.Q`, the comparison succeeding** (Rocq `mem_exec_amo_16`, the
retire arm): the exclusive 16-byte store of the pair `x[rs2+1]:x[rs2]`, the
pair `rd` := loaded. -/
theorem umo_amocas16_ok (hD : UmoFoot D) (orc : UOrc) (s : UWSt) (hU : UxcCfg s) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (aq rl : Bool) (i2 i1 rd : BitVec 5)
    (hal : is_aligned_vaddr (.Virtaddr (uxaXget s.file i1)) 16 = true)
    (pa : BitVec 64) (pbmt : page_based_mem_type) (s1 : UWSt) (orc1 : UOrc) (ht1 : TriggersOff D s1)
    (htr : runRW D orc s (translateAddr (.Virtaddr (uxaXget s.file i1)) (umoAcc .AMOCAS aq rl) .User) =
      some (.Ok (.Physaddr pa, pbmt, ()), s1, orc1))
    (hea : runRW D orc1 s1 (mem_write_ea (.Physaddr pa) 16 .User (umoAcc .AMOCAS aq rl) pbmt (aq && rl) rl true) =
      some (.Ok (), s1, orc1))
    (v : BitVec (8 * 16))
    (hrd : runRW D orc1 s1 (mem_read (umoAcc .AMOCAS aq rl) pbmt .User (.Physaddr pa) 16 aq (aq && rl) true) =
      some (.Ok v, umoRv s1, orc1))
    (hc : v = umoXpair s1.file rd)
    (hwr : ∀ x : BitVec (8 * 16), runRW D orc1 (umoRv s1)
      (mem_write_value (.Physaddr pa) 16 x .User (umoAcc .AMOCAS aq rl) pbmt (aq && rl) rl true) =
      some (.Ok true, umoSt s1 pa 16 x, orc1)) :
    runRW D orc s (execute (.AMO (.AMOCAS, aq, rl, .Regidx i2, .Regidx i1, 16, .Regidx rd))) =
      some (RETIRE_SUCCESS, umoWrPair (umoSt s1 pa 16 (umoXpair s1.file i2)) rd v, orc1) := by
  have hga := umo_gtda_zero hD orc s hU hp i1 (umoAcc .AMOCAS aq rl) 16
  have hx := umo_rX_pair hD.ctl.alu
  have hwx := umo_wX_pair hD.ctl.alu
  have hW : ((16 : Nat) ≤b (↑Functions.xlen_bytes * (2 : Int)).toNat) = true := by decide
  have hw8 : ((16 : Nat) ≤b Functions.xlen_bytes) = false := by decide
  simp only [umoAcc] at hwr
  have ha := fun x val => ((ht1.umoSt pa 16 x).umoWrPair rd val).afterMem
  have hcmp : (v != umoXpair s1.file rd) = false := by subst v; exact bne_self_eq_false _
  umo_load
  simp only [runRW_bind, hx, Option.bind_some, umoRv_file]
  try sail_norm
  repeat first
    | simp only [runRW_bind, Option.bind_some, runRW_pure, trunc, Sail.BitVec.truncate,
        BitVec.setWidth_eq, hcmp, hwr]
    | sail_norm
  try umo_finish
  repeat erw [BitVec.signExtend_eq]
  try rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`AMOCAS.Q`, the comparison failing**: no store; the pair `rd` :=
loaded; the reservation stays. -/
theorem umo_amocas16_fail (hD : UmoFoot D) (orc : UOrc) (s : UWSt) (hU : UxcCfg s) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (aq rl : Bool) (i2 i1 rd : BitVec 5)
    (hal : is_aligned_vaddr (.Virtaddr (uxaXget s.file i1)) 16 = true)
    (pa : BitVec 64) (pbmt : page_based_mem_type) (s1 : UWSt) (orc1 : UOrc) (ht1 : TriggersOff D s1)
    (htr : runRW D orc s (translateAddr (.Virtaddr (uxaXget s.file i1)) (umoAcc .AMOCAS aq rl) .User) =
      some (.Ok (.Physaddr pa, pbmt, ()), s1, orc1))
    (hea : runRW D orc1 s1 (mem_write_ea (.Physaddr pa) 16 .User (umoAcc .AMOCAS aq rl) pbmt (aq && rl) rl true) =
      some (.Ok (), s1, orc1))
    (v : BitVec (8 * 16))
    (hrd : runRW D orc1 s1 (mem_read (umoAcc .AMOCAS aq rl) pbmt .User (.Physaddr pa) 16 aq (aq && rl) true) =
      some (.Ok v, umoRv s1, orc1))
    (hc : v ≠ umoXpair s1.file rd) :
    runRW D orc s (execute (.AMO (.AMOCAS, aq, rl, .Regidx i2, .Regidx i1, 16, .Regidx rd))) =
      some (RETIRE_SUCCESS, umoWrPair (umoRv s1) rd v, orc1) := by
  have hga := umo_gtda_zero hD orc s hU hp i1 (umoAcc .AMOCAS aq rl) 16
  have hx := umo_rX_pair hD.ctl.alu
  have hwx := umo_wX_pair hD.ctl.alu
  have hW : ((16 : Nat) ≤b (↑Functions.xlen_bytes * (2 : Int)).toNat) = true := by decide
  have hw8 : ((16 : Nat) ≤b Functions.xlen_bytes) = false := by decide
  have ha := fun val => (ht1.umoRv.umoWrPair rd val).afterMem
  have hcmp : (v != umoXpair s1.file rd) = true := by rw [bne_iff_ne]; exact hc
  umo_load
  simp only [runRW_bind, hx, Option.bind_some, umoRv_file]
  try sail_norm
  repeat first
    | simp only [runRW_bind, runRW_pure, trunc, Sail.BitVec.truncate,
        BitVec.setWidth_eq, hcmp]
    | sail_norm
  try umo_finish
  repeat erw [BitVec.signExtend_eq]
  try rfl


end

end MachCSL
