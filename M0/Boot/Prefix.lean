import M0.Boot.Paging.BareBlock

/-! Certificate for the contiguous code between the SBI handoff and the
first SFENCE.VMA. Each constant is checked against the loaded ELF. -/

namespace M0.Bare
open MachCSL LeanRV64D

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def entryPC : Addr := KA._start
def fencePC : Addr := rv_pc% KA._start [51]

def prefixRows : List Row := rv_rows% KA.snapshot [entryPC, fencePC]

theorem prefix_count : prefixRows.length = 51 := by decide +kernel

theorem prefix_end : finalPC entryPC prefixRows = fencePC := by decide +kernel

private theorem get_set (r : RegMap) (d j : Reg) (w : BitVec 64) :
    (r.set d w).get j = if j = 0#5 then 0#64 else if j = d then w else r.get j := by
  by_cases h : j = 0#5 <;> simp [RegMap.get, RegMap.set, h]

theorem prefix_checks [platform : Board] [BootWindow] (r : RegMap) : checks entryPC r prefixRows = true := by
  simp +decide only [prefixRows, checks, base, short, MachCSL.Binary.Row.npc, instrLen, MachCSL.Binary.Op.next, MachCSL.Binary.Op.valid, BootWindow.ram,
    get_set, ite_true, ite_false]

theorem prefix_writes (r : RegMap) : writes entryPC r prefixRows = bootStores := by
  simp +decide only [prefixRows, writes, base, short, MachCSL.Binary.Row.npc, instrLen, MachCSL.Binary.Op.next, MachCSL.Binary.Op.writes,
    get_set, ite_true, ite_false, List.nil_append, List.cons_append]

/-- Only the temporary registers change. In particular the kernel still
has the handoff values of a0 and a1. -/
def fenceRegs (r : RegMap) : RegMap :=
  ((((r.set 5 (kPtr KA.l3PPN)).set 6 (KA.rootPageTable + 0xff8)).set 7 0xff0).set 28 (KA.bootL2 + 16)).set 29 0x200000

theorem prefix_regs (r : RegMap) : finalRegs entryPC r prefixRows = fenceRegs r := by
  simp +decide only [prefixRows, finalRegs, base, short, MachCSL.Binary.Row.npc, instrLen, MachCSL.Binary.Op.next,
    get_set, ite_true, ite_false]
  funext i
  by_cases h5 : i = 5#5
  · subst i; simp +decide [RegMap.set, fenceRegs, entryPC, KA._start]
  by_cases h6 : i = 6#5
  · subst i; simp +decide [RegMap.set, fenceRegs, entryPC, KA._start]
  by_cases h7 : i = 7#5
  · subst i; simp +decide [RegMap.set, fenceRegs]
  by_cases h28 : i = 28#5
  · subst i; simp +decide [RegMap.set, fenceRegs, entryPC, KA._start]
  by_cases h29 : i = 29#5
  · subst i; simp +decide [RegMap.set, fenceRegs]
  simp [RegMap.set, fenceRegs, h5, h6, h7, h28, h29]

/-- From the handoff to the first SFENCE.VMA. All five words in
`bootStores` are returned with full physical ownership. -/
theorem prefix_wp [platform : Board] [BootWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (cpu : CPU) (c : MConf) (r : RegMap)
    (hc : SConfBare (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (he : c.menvcfg = menvcfgS)
    (hbin : matchesELF img entryPC prefixRows = true) :
    block (GF := GF) img cpu c entryPC r prefixRows fencePC (fenceRegs r) bootStores := by
  have h := verify img cpu c hc hmie he entryPC r prefixRows hbin (prefix_checks r)
  rw [prefix_end, prefix_regs, prefix_writes] at h
  exact h

end M0.Bare
