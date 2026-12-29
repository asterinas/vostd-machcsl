import M0.Boot.Paging.Switch

/-! The 16 steps from the first fence up to the jump. The CSRRW
changes the fetch configuration for the CSRRS that reads SATP back. -/

namespace M0.Switch
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def rows : Code :=
  rv_code% KA.snapshot [(rv_pc% KA._start [51]), (rv_pc% KA._start [61]),
    (rv_pc% KA._start [71]), (rv_pc% KA._start [77])]

theorem row_count : rows.length = 16 := by decide +kernel

def jumpRegs (r : RegMap) : RegMap :=
  ((r.set 6#5 (PagingMode.sv48.satp KA.rootPPN)).set 2#5 KA.sp).set 5#5 highPC

variable [platform : Board]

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

theorem switch_path [BootWindow] (cpu : CPU) (c : MConf) (r : RegMap)
    (hc : SConfBare (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (he : c.menvcfg = menvcfgS) :
    path (GF := GF) cpu c fencePC r rows (enabled c) highPC (jumpRegs r) := by
  have hk := enabled_ok hc he
  have hp := hk.1
  let r1 := r.set 5#5 (KA._start + 0x10b6)
  let r2 := r1.set 5#5 KA.rootPageTable
  let r3 := r2.set 6#5 0xfffffffffffffff9
  let r4 := r3.set 6#5 0x9000000000000000
  let r5 := r4.set 5#5 KA.linked.tablePPN
  let r6 := r5.set 5#5 (PagingMode.sv48.satp KA.rootPPN)
  let r7 := r6.set 6#5 (PagingMode.sv48.satp KA.rootPPN)
  let r8 := r7.set 2#5 KA.sp
  let r9 := r8.set 2#5 KA.sp
  let r10 := r9.set 5#5 (PcRel.upper 0 highPC)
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
  refine step (c' := c) (pc' := (rv_pc% KA._start [52])) (r' := r) hc.1 hmie he
    (bare_fetch cpu c hc (rv_pc% KA._start [51])) (identity_sfence cpu c hc.1 _ _ r) ?_
  refine step (c' := c) (pc' := (rv_pc% KA._start [53])) (r' := r1) hc.1 hmie he
    (bare_fetch cpu c hc (rv_pc% KA._start [52]))
    ((write_reg (execSpecF_auipc cpu _ c _ _ 1 5 (by decide) r) (KA._start + 0x10b6) (by decide +kernel)).frameL _) ?_
  refine step (c' := c) (pc' := (rv_pc% KA._start [54])) (r' := r2) hc.1 hmie he
    (bare_fetch cpu c hc (rv_pc% KA._start [53]))
    ((write_reg (execSpecF_addi cpu _ c _ _ 0xf4a 5 5 (by decide) r1) KA.rootPageTable (by simp +decide [r1, RegMap.get])).frameL _) ?_
  refine step (c' := c) (pc' := (rv_pc% KA._start [55])) (r' := r3) hc.1 hmie he
    (bare_fetch cpu c hc (rv_pc% KA._start [54]))
    ((write_reg (execSpecF_addi cpu _ c _ _ 0xff9 6 0 (by decide) r2) 0xfffffffffffffff9 (by simp +decide [RegMap.get])).frameL _) ?_
  refine step (c' := c) (pc' := (rv_pc% KA._start [56])) (r' := r4) hc.1 hmie he
    (bare_fetch cpu c hc (rv_pc% KA._start [55]))
    ((write_reg (execSpecF_slli cpu _ c _ _ 60 6 6 (by decide) r3) 0x9000000000000000 (by simp +decide [r3, RegMap.get])).frameL _) ?_
  refine step (c' := c) (pc' := (rv_pc% KA._start [57])) (r' := r5) hc.1 hmie he
    (bare_fetch cpu c hc (rv_pc% KA._start [56]))
    ((write_reg (execSpecF_srli cpu _ c _ _ 12 5 5 (by decide) r4) KA.rootPPN (by simp +decide [r4, r3, r2, RegMap.set, RegMap.get])).frameL _) ?_
  refine step (c' := c) (pc' := (rv_pc% KA._start [58])) (r' := r6) hc.1 hmie he
    (bare_fetch cpu c hc (rv_pc% KA._start [57]))
    ((write_reg (execSpecF_or cpu _ c _ _ 5 5 6 (by decide) r5) (PagingMode.sv48.satp KA.rootPPN) (by simp +decide [r5, r4, RegMap.set, RegMap.get])).frameL _) ?_
  refine step (c' := enabled c) (pc' := (rv_pc% KA._start [59])) (r' := r6) hc.1 hmie he
    (bare_fetch cpu c hc (rv_pc% KA._start [58]))
    ((PagingMode.sv48.execSpecF_csrw_satp cpu c false hc.1 _ _ 5 r6 KA.rootPPN rfl).frameL _) ?_
  refine step (c' := enabled c) (pc' := (rv_pc% KA._start [60])) (r' := r7) hp hmie he
    (paged_fetch cpu (enabled c) hk (rv_pc% KA._start [59]))
    ((read_satp cpu (enabled c) hp _ _ r6).frameL _) ?_
  refine step (c' := enabled c) (pc' := (rv_pc% KA._start [71])) (r' := r7) hp hmie he
    (paged_fetch cpu (enabled c) hk (rv_pc% KA._start [60]))
    ((execSpecF_btype cpu _ (enabled c) (rv_pc% KA._start [60]) (rv_pc% KA._start [61]) 0x26 5 6 (by decide) .BEQ r7
      (by decide +kernel)).frameL _) ?_
  refine step (c' := enabled c) (pc' := (rv_pc% KA._start [72])) (r' := r7) hp hmie he
    (paged_fetch cpu (enabled c) hk (rv_pc% KA._start [71])) (identity_sfence cpu _ hp _ _ r7) ?_
  refine step (c' := enabled c) (pc' := (rv_pc% KA._start [73])) (r' := r8) hp hmie he
    (paged_fetch cpu (enabled c) hk (rv_pc% KA._start [72]))
    ((write_reg (execSpecF_lui cpu _ _ _ _ 0x80245 2 (by decide) r7) KA.sp (by decide +kernel)).frameL _) ?_
  refine step (c' := enabled c) (pc' := (rv_pc% KA._start [74])) (r' := r9) hp hmie he
    (paged_fetch cpu (enabled c) hk (rv_pc% KA._start [73]))
    ((write_reg (execSpecF_addi cpu _ _ _ _ 0 2 2 (by decide) r8) KA.sp (by simp +decide [r8, RegMap.get])).frameL _) ?_
  refine step (c' := enabled c) (pc' := (rv_pc% KA._start [75])) (r' := r10) hp hmie he
    (paged_fetch cpu (enabled c) hk (rv_pc% KA._start [74]))
    ((write_reg (execSpecF_lui cpu _ _ _ _ (PcRel.hi20 0 highPC) 5 (by decide) r9) (PcRel.upper 0 highPC) (by decide +kernel)).frameL _) ?_
  refine step (c' := enabled c) (pc' := (rv_pc% KA._start [76])) (r' := r11) hp hmie he
    (paged_fetch cpu (enabled c) hk (rv_pc% KA._start [75]))
    ((write_reg (execSpecF_addi cpu _ _ _ _ (PcRel.lo12 0 highPC) 5 5 (by decide) r10) highPC (by
      change PcRel.upper 0 highPC + BitVec.signExtend 64 (PcRel.lo12 0 highPC) = highPC
      decide +kernel)).frameL _) ?_
  have hj := execSpecF_ret cpu (DFrac.own 1) (enabled c) false hp (rv_pc% KA._start [76]) (rv_pc% KA._start [77]) 5 r11
  have hv : r11.get 5 = highPC := by simp [r11, RegMap.get]
  rw [hv, show jumpPc highPC = highPC by decide +kernel] at hj
  refine step (c' := enabled c) (pc' := highPC) (r' := r11) hp hmie he
    (paged_fetch cpu (enabled c) hk (rv_pc% KA._start [76]))
    (hj.frameL _) ?_
  exact done cpu _ _ _

end M0.Switch
