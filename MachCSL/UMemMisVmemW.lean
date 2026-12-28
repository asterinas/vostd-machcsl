/-
User stores spanning at most two pages

A plain data store at User privilege may be unaligned. The V2 loop writes
the low part first. A translation fault on the first part writes no bytes.
A fault on the second part leaves the completed low write visible.
`UMemFrStore` proves these compositions with a frame for disjoint bytes.
-/
import MachCSL.UMemMisVmemR
import MachCSL.UMemMisTrv

namespace MachCSL

variable [platform : Board] [TorRam]

variable {mode : PagingMode}

open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

set_option hygiene false in
/-- Reduce the in-page store to the first translated write. -/
macro "umm_store_inpage" : tactic => `(tactic| (
  unfold vmem_write_addr
  umm_vmem_front hp (umm_split_on_page_boundary_intra va w h0 h8 hpg)
  have pos : ((w : Int) >b 0) = true := by simp [h0]
  simp only [pos, ite_true, runE_bind, run_liftM, runRW_bind, Option.bind_some, runRW_pure,
    umm_address hp]
  sail_norm
  simp only [runRW_bind, Bool.not_false, Bool.and_true]
  generalize hc : (true && ((0 : Int) >b 0)) = c
  have hf : (true && ((0 : Int) >b 0)) = false := by decide
  rw [hf] at hc
  subst c
  dsimp only [umm_ite_false]))

set_option hygiene false in
/-- Reduce a split store to the low part of the generated loop. -/
macro "umm_store_low" : tactic => `(tactic| (
  obtain ⟨hp0, hpw⟩ := umm_lo_bounds va w hpg
  unfold vmem_write_addr
  umm_vmem_front hp (umm_split_on_page_boundary_straddle va w h8 hpg)
  have pos : ((ummLo va : Int) >b 0) = true := by simp [hp0]
  have high : ((w : Int) - ↑(ummLo va) >b 0) = true := by simp only [decide_eq_true_eq]; omega
  simp only [high, pos, ite_true, runE_bind, run_liftM, runRW_bind,
    Option.bind_some, runRW_pure, umm_address hp]
  sail_norm
  simp only [runRW_bind, Bool.not_false, Bool.and_true]
  generalize hc : (true && ((w : Int) - ↑(ummLo va) >b 0)) = c
  rw [high, Bool.true_and] at hc
  subst c
  dsimp only [umm_ite_true]))

/-- **The (low or only) part's translation faults**: the store's fault, at
its address; nothing is written. -/
theorem umm_vmem_write_addr_err1 (D : UFoot) (hD : UmaTrapFoot D) (orc : UOrc) (s : UWSt) (hp : UtrPins D s mode) (ht : TriggersOff D s)
    (va : BitVec 64) (w : Nat) (h0 : 0 < w) (h8 : w ≤ 8) (data : BitVec (8 * w)) (e : ExceptionContext) (s1 : UWSt)
    (o1 : UOrc)
    (htr : runRW D orc s (translateAddr (.Virtaddr va) (.Store .Data) .User) = some (.Err (e, ()), s1, o1)) :
    runRW D orc s (vmem_write_addr (.Virtaddr va) w data (.Store .Data) ummUser false false false) =
      some (.Err (.Trap (s1.file .cur_privilege, e, s1.file .PC)), s1, o1) := by
  by_cases hpg : ummInPage va w
  · umm_store_inpage
    rw [umm_translate_and_write_value_err D orc s va _ _ e s1 o1 hD htr]
    rfl
  · umm_store_low
    rw [umm_translate_and_write_value_err D orc s va _ _ e s1 o1 hD htr]
    rfl

end MachCSL
