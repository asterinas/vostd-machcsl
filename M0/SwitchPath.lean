import M0.Switch

/-! The 16 steps from the first fence up to the jump. The CSRRW
changes the fetch configuration for the CSRRS that reads SATP back. -/

namespace M0.Switch
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

private def fence := base 0x12000073 (.explicit (.SFENCE_VMA (.Regidx 0, .Regidx 0)))

def rows : Code :=
  [(0x802000b2, fence),
   (0x802000b6, base 0x00001297 (.auipc 5 1)),
   (0x802000ba, base 0xf4a28293 (.addi 5 5 0xf4a)),
   (0x802000be, short 0x13725365 (.C_LI (0x39, .Regidx 6)) (.addi 6 0 0xff9)),
   (0x802000c0, short 0xd2931372 (.C_SLLI (0x3c, .Regidx 6)) (.slli 6 6 60)),
   (0x802000c2, base 0x00c2d293 (.srli 5 5 12)),
   (0x802000c6, base 0x0062e2b3 (.explicit (.RTYPE (.Regidx 6, .Regidx 5, .Regidx 5, .OR)))),
   (0x802000ca, base 0x18029073 (.explicit (.CSRReg (0x180, .Regidx 5, .Regidx 0, .CSRRW)))),
   (0x802000ce, base 0x18002373 (.explicit (.CSRReg (0x180, .Regidx 0, .Regidx 6, .CSRRS)))),
   (0x802000d2, base 0x02628363 (.branch .BEQ 5 6 0x26)),
   (0x802000f8, fence),
   (0x802000fc, base 0x80245137 (.lui 2 0x80245)),
   (0x80200100, base 0x00010113 (.addi 2 2 0)),
   (0x80200104, base 0x8025e2b7 (.lui 5 0x8025e)),
   (0x80200108, base 0x1a228293 (.addi 5 5 0x1a2)),
   (0x8020010c, short 0x00018282 (.C_JR (.Regidx 5))
     (.explicit (.JALR (0, .Regidx 5, .Regidx 0))))]

theorem row_count : rows.length = 16 := by decide +kernel

def jumpRegs (r : RegMap) : RegMap :=
  ((r.set 6#5 (PagingMode.sv48.satp 0x80201)).set 2#5 0xffffffff80245000).set 5#5 highPC

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [CurCtx] in
private theorem write_reg {cpu : CPU} {c : MConf} {r : RegMap} {pc npc : Addr}
    {i : instruction} {rd : Reg} {v : BitVec 64}
    (h : execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc npc
      (gprFile cpu r) (gprFile cpu (r.set rd v)))
    (w : BitVec 64) (hv : v = w) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc npc
      (gprFile cpu r) (gprFile cpu (r.set rd w)) := by
  rw [← hv]; exact h

theorem switch_path (cpu : CPU) (c : MConf) (r : RegMap)
    (hc : SConfBare (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (he : c.menvcfg = menvcfgS) :
    path (GF := GF) cpu c fencePC r rows (enabled c) highPC (jumpRegs r) := by
  have hk := enabled_ok hc he
  have hp := hk.1
  let r1 := r.set 5#5 0x802010b6
  let r2 := r1.set 5#5 0x80201000
  let r3 := r2.set 6#5 0xfffffffffffffff9
  let r4 := r3.set 6#5 0x9000000000000000
  let r5 := r4.set 5#5 0x80201
  let r6 := r5.set 5#5 (PagingMode.sv48.satp 0x80201)
  let r7 := r6.set 6#5 (PagingMode.sv48.satp 0x80201)
  let r8 := r7.set 2#5 0xffffffff80245000
  let r9 := r8.set 2#5 0xffffffff80245000
  let r10 := r9.set 5#5 0xffffffff8025e000
  let r11 := r10.set 5#5 highPC
  have hout : r11 = jumpRegs r := by
    funext i
    by_cases a : i = 5#5
    · subst i; rfl
    by_cases b : i = 6#5
    · subst i; rfl
    by_cases d : i = 2#5
    · subst i; rfl
    simp only [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, jumpRegs, RegMap.set,
      ite_eq_right a, ite_eq_right b, ite_eq_right d]
  rw [← hout]
  unfold rows fencePC
  refine step (c' := c) (pc' := 0x802000b6) (r' := r) hc.1 hmie he
    (bare_fetch cpu c hc 0x802000b2) (identity_sfence cpu c hc.1 _ _ r) ?_
  refine step (c' := c) (pc' := 0x802000ba) (r' := r1) hc.1 hmie he
    (bare_fetch cpu c hc 0x802000b6)
    ((write_reg (execSpecF_auipc cpu _ c _ _ 1 5 (by decide) r) 0x802010b6 (by decide +kernel)).frameL _) ?_
  refine step (c' := c) (pc' := 0x802000be) (r' := r2) hc.1 hmie he
    (bare_fetch cpu c hc 0x802000ba)
    ((write_reg (execSpecF_addi cpu _ c _ _ 0xf4a 5 5 (by decide) r1) 0x80201000 (by simp +decide [r1, RegMap.get])).frameL _) ?_
  refine step (c' := c) (pc' := 0x802000c0) (r' := r3) hc.1 hmie he
    (bare_fetch cpu c hc 0x802000be)
    ((write_reg (execSpecF_addi cpu _ c _ _ 0xff9 6 0 (by decide) r2) 0xfffffffffffffff9 (by simp +decide [RegMap.get])).frameL _) ?_
  refine step (c' := c) (pc' := 0x802000c2) (r' := r4) hc.1 hmie he
    (bare_fetch cpu c hc 0x802000c0)
    ((write_reg (execSpecF_slli cpu _ c _ _ 60 6 6 (by decide) r3) 0x9000000000000000 (by simp +decide [r3, RegMap.get])).frameL _) ?_
  refine step (c' := c) (pc' := 0x802000c6) (r' := r5) hc.1 hmie he
    (bare_fetch cpu c hc 0x802000c2)
    ((write_reg (execSpecF_srli cpu _ c _ _ 12 5 5 (by decide) r4) 0x80201 (by simp +decide [r4, r3, r2, RegMap.set, RegMap.get])).frameL _) ?_
  refine step (c' := c) (pc' := 0x802000ca) (r' := r6) hc.1 hmie he
    (bare_fetch cpu c hc 0x802000c6)
    ((write_reg (execSpecF_or cpu _ c _ _ 5 5 6 (by decide) r5) (PagingMode.sv48.satp 0x80201) (by simp +decide [r5, r4, RegMap.set, RegMap.get])).frameL _) ?_
  refine step (c' := enabled c) (pc' := 0x802000ce) (r' := r6) hc.1 hmie he
    (bare_fetch cpu c hc 0x802000ca)
    ((PagingMode.sv48.execSpecF_csrw_satp cpu c false hc.1 _ _ 5 r6 0x80201 rfl).frameL _) ?_
  refine step (c' := enabled c) (pc' := 0x802000d2) (r' := r7) hp hmie he
    (paged_fetch cpu (enabled c) hk 0x802000ce)
    ((read_satp cpu (enabled c) hp _ _ r6).frameL _) ?_
  refine step (c' := enabled c) (pc' := 0x802000f8) (r' := r7) hp hmie he
    (paged_fetch cpu (enabled c) hk 0x802000d2)
    ((execSpecF_btype cpu _ (enabled c) 0x802000d2 0x802000d6 0x26 5 6 (by decide) .BEQ r7
      (by decide +kernel)).frameL _) ?_
  refine step (c' := enabled c) (pc' := 0x802000fc) (r' := r7) hp hmie he
    (paged_fetch cpu (enabled c) hk 0x802000f8) (identity_sfence cpu _ hp _ _ r7) ?_
  refine step (c' := enabled c) (pc' := 0x80200100) (r' := r8) hp hmie he
    (paged_fetch cpu (enabled c) hk 0x802000fc)
    ((write_reg (execSpecF_lui cpu _ _ _ _ 0x80245 2 (by decide) r7) 0xffffffff80245000 (by decide +kernel)).frameL _) ?_
  refine step (c' := enabled c) (pc' := 0x80200104) (r' := r9) hp hmie he
    (paged_fetch cpu (enabled c) hk 0x80200100)
    ((write_reg (execSpecF_addi cpu _ _ _ _ 0 2 2 (by decide) r8) 0xffffffff80245000 (by simp +decide [r8, RegMap.get])).frameL _) ?_
  refine step (c' := enabled c) (pc' := 0x80200108) (r' := r10) hp hmie he
    (paged_fetch cpu (enabled c) hk 0x80200104)
    ((write_reg (execSpecF_lui cpu _ _ _ _ 0x8025e 5 (by decide) r9) 0xffffffff8025e000 (by decide +kernel)).frameL _) ?_
  refine step (c' := enabled c) (pc' := 0x8020010c) (r' := r11) hp hmie he
    (paged_fetch cpu (enabled c) hk 0x80200108)
    ((write_reg (execSpecF_addi cpu _ _ _ _ 0x1a2 5 5 (by decide) r10) highPC (by simp +decide [r10, RegMap.get])).frameL _) ?_
  have hj := execSpecF_ret cpu (DFrac.own 1) (enabled c) false hp 0x8020010c 0x8020010e 5 r11
  have hv : r11.get 5 = highPC := by simp [r11, RegMap.get]
  rw [hv, show jumpPc highPC = highPC by decide +kernel] at hj
  refine step (c' := enabled c) (pc' := highPC) (r' := r11) hp hmie he
    (paged_fetch cpu (enabled c) hk 0x8020010c)
    (hj.frameL _) ?_
  exact done cpu _ _ _

end M0.Switch
