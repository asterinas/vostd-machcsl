import M0.SbiCall

/-! All seventeen calls in the first console write. The payload bytes
come from the checked immediates. No success flag or return value is used
to justify the next call. -/

namespace M0.Sbi
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def lastCall : Addr := (KA.riscv_boot + 0x110)

def liRegs (r : RegMap) (imm : BitVec 12) : RegMap :=
  (r.set 16 2).set 10 (BitVec.signExtend 64 imm)

def argOK (a : Arg) : Prop :=
  fetchOK a.pc ∧ fetchOK (a.pc + 2) ∧ fetchOK (a.pc + 6) ∧
  (BitVec.signExtend 64 a.imm).toNat < 256

instance (a : Arg) : Decidable (argOK a) := by unfold argOK; infer_instance

def linked (pc : Addr) : List Arg → Bool
  | [] => pc == (KA.riscv_boot + 0x10c)
  | a :: xs => pc == a.pc && decide (argOK a) && linked (a.pc + 6 + 4) xs

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  {cpu : CPU} {vec : Addr} {F : IProp GF}

private theorem li_step (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (pc npc : Addr) (i : Row) (rd : Reg) (imm : BitVec 12)
    (hd : rd ≠ 0#5) (he : i.op.ast = (MachCSL.Binary.Op.addi rd 0 imm).ast)
    (hn : i.npc pc = npc) (hf : fetchOK pc) :
    path (GF := GF) cpu c pc (gprFile cpu r) [(pc, i)] npc
      (gprFile cpu (r.set rd (BitVec.signExtend 64 imm))) := by
  refine step (pc' := npc) (P' := gprFile cpu (r.set rd (BitVec.signExtend 64 imm)))
    hc ?_ (done cpu c npc _) hf
  rw [he, hn]
  have h := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c pc npc imm rd 0#5 hd r
  rw [RegMap.get_zero, BitVec.zero_add] at h
  exact h.frameL _

private theorem block.prepare {pc target : Addr} {xs ys : Switch.Code}
    (hy : block cpu vec F target target ys Args) (imm : BitVec 12)
    (hb : (BitVec.signExtend 64 imm).toNat < 256)
    (hx : ∀ (c : MConf) (r : RegMap), Config (GF := GF) c →
      path (GF := GF) cpu c pc (gprFile cpu r) xs target (gprFile cpu (liRegs r imm))) :
    block cpu vec F pc target (xs ++ ys) := by
  intro img c r hc hr hl hw
  rw [codeOK_append, Bool.and_eq_true] at hw
  have h := hx c r hc img hw.1
  have ha : Args (liRegs r imm) := ⟨⟨⟨hl.1.sp, hl.1.dtbPtr, hl.1.hart, hl.1.serial,
    hl.1.sie⟩, hl.2.1, hl.2.2⟩, rfl, hb⟩
  unfold resumeAt at h
  iintro ⟨Hw, Hc, Hclk, Hp, HT, Hr, Htrap, HF, HΦ⟩
  icases windows_append img xs ys $$ Hw with ⟨Hx, Hy⟩
  iapply h
  iframe Hx Hc Hclk Hp HT Hr
  iintro Hc Hclk Hp HT Hr
  iapply (hy img c (liRegs r imm) hc hr ha hw.2)
  iframe Hy Hc Hclk Hp HT Hr Htrap HF HΦ

variable (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
include hs hd

theorem arg_block (a : Arg) (ha : argOK a) : block cpu vec F a.pc (a.pc + 6) a.code := by
  obtain ⟨h1, h2, h3, hb⟩ := ha
  have hy := single hs hd (a.pc + 6) h3
  refine hy.prepare (xs := [(a.pc, setFunction), (a.pc + 2, a.row)]) a.imm hb ?_
  intro c r hc
  have hn : a.row.npc (a.pc + 2) = a.pc + 6 := by
    rw [MachCSL.Binary.Row.npc, a.width, BitVec.add_assoc]
    rfl
  exact (li_step cpu hc r a.pc (a.pc + 2) setFunction 16 2 (by decide) rfl rfl h1).append
    (li_step cpu hc _ _ _ a.row 10 a.imm (by decide) a.ast hn h2)

theorem last_block : block cpu vec F (KA.riscv_boot + 0x10c) lastCall lastRows := by
  have hy := single hs hd lastCall (by decide +kernel)
  refine hy.prepare (xs := [((KA.riscv_boot + 0x10c), setFunctionLast), ((KA.riscv_boot + 0x10e), newline)])
    10 (by decide +kernel) ?_
  intro c r hc
  exact (li_step cpu hc r (KA.riscv_boot + 0x10c) (KA.riscv_boot + 0x10e) setFunctionLast 16 2
    (by decide) rfl rfl (by decide +kernel)).append
    (li_step cpu hc _ _ _ newline 10 10 (by decide) rfl rfl (by decide +kernel))

theorem body (pc : Addr) (xs : List Arg) (h : linked pc xs = true) :
    block cpu vec F pc lastCall (xs.flatMap Arg.code ++ lastRows) := by
  induction xs generalizing pc with
  | nil =>
    simp only [linked, beq_iff_eq] at h
    subst pc
    exact last_block hs hd
  | cons a xs ih =>
    rw [linked, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ha⟩, hx⟩ := h
    rw [List.flatMap_cons, List.append_assoc]
    exact (arg_block hs hd a ha).append (ih _ hx)

theorem calls : block cpu vec F Rust.firstCall lastCall rows Args :=
  (single hs hd Rust.firstCall (by decide +kernel)).append (body hs hd _ args (by decide +kernel))

end M0.Sbi
