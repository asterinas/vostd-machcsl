import M0.BareBlock

/-! Certificate for the contiguous code between the SBI handoff and the
first SFENCE.VMA. Each constant is checked against the loaded ELF. -/

namespace M0.Bare
open MachCSL LeanRV64D

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def entryPC : Addr := 0x80200000
def fencePC : Addr := 0x802000b2

def prefixRows : List Row :=
  [
   -- Check that the physical base is 2 MiB aligned.
   base  0x00000297 (.auipc 5 0x0),
   base  0x00028293 (.addi 5 5 0x0),
   base  0x00200337 (.lui 6 0x200),
   short 0xf333137d (.C_ADDI (0x3f, .Regidx 6)) (.addi 6 6 0xfff),
   base  0x0062f333 (.and 6 5 6),
   base  0x0e031263 (.branch .BNE 6 0 0xe4),
   -- Check the physical end against the bootstrap limit.
   base  0x0008f397 (.auipc 7 0x8f),
   base  0x5b238393 (.addi 7 7 0x5b2),
   short 0x13164305 (.C_LI (0x1, .Regidx 6)) (.addi 6 0 0x1),
   short 0x6a631316 (.C_SLLI (0x25, .Regidx 6)) (.slli 6 6 0x25),
   base  0x0c736a63 (.branch .BLTU 6 7 0xd4),
   -- Compute and store __kernel_loaded_offset.
   base  0x80200337 (.lui 6 0x80200),
   base  0x00030313 (.addi 6 6 0x0),
   base  0x40530333 (.sub 6 6 5),
   base  0x0008be17 (.auipc 28 0x8b),
   base  0x34ee0e13 (.addi 28 28 0x34e),
   base  0x006e3023 (.sd 28 6),
   -- Install the high 2 MiB leaf. One iteration covers this image.
   base  0x00004e17 (.auipc 28 0x4),
   base  0xfc2e0e13 (.addi 28 28 0xfc2),
   short 0x0eb70e21 (.C_ADDI (0x8, .Regidx 28)) (.addi 28 28 0x8),
   base  0x00200eb7 (.lui 29 0x200),
   base  0x0022d313 (.srli 6 5 0x2),
   base  0x0cf36313 (.ori 6 6 0xcf),
   base  0x006e3023 (.sd 28 6),
   short 0x92f60e21 (.C_ADDI (0x8, .Regidx 28)) (.addi 28 28 0x8),
   short 0xe8e392f6 (.C_ADD (.Regidx 5, .Regidx 29)) (.add 5 5 29),
   base  0xfe72e8e3 (.branch .BLTU 5 7 0x1ff0),
   -- Point the Sv39 fallback table at the shared leaf table.
   base  0x00004297 (.auipc 5 0x4),
   base  0xfa028293 (.addi 5 5 0xfa0),
   base  0x0022d293 (.srli 5 5 0x2),
   base  0x0012e293 (.ori 5 5 0x1),
   short 0x13c16385 (.C_LUI (0x1, .Regidx 7)) (.lui 7 0x1),
   short 0x331713c1 (.C_ADDI (0x30, .Regidx 7)) (.addi 7 7 0xff0),
   base  0x00003317 (.auipc 6 0x3),
   base  0xf8c30313 (.addi 6 6 0xf8c),
   short 0x3023931e (.C_ADD (.Regidx 6, .Regidx 7)) (.add 6 6 7),
   base  0x00533023 (.sd 6 5),
   -- Install the corresponding Sv48 pointer.
   base  0x00002317 (.auipc 6 0x2),
   base  0xf7e30313 (.addi 6 6 0xf7e),
   short 0x3023931e (.C_ADD (.Regidx 6, .Regidx 7)) (.add 6 6 7),
   base  0x00533023 (.sd 6 5),
   -- Link the Sv48 root.
   base  0x00001317 (.auipc 6 0x1),
   base  0xf7030313 (.addi 6 6 0xf70),
   short 0x12e16285 (.C_LUI (0x1, .Regidx 5)) (.lui 5 0x1),
   short 0x931612e1 (.C_ADDI (0x38, .Regidx 5)) (.addi 5 5 0xff8),
   short 0x22979316 (.C_ADD (.Regidx 6, .Regidx 5)) (.add 6 6 5),
   base  0x00002297 (.auipc 5 0x2),
   base  0xf6228293 (.addi 5 5 0xf62),
   base  0x0022d293 (.srli 5 5 0x2),
   base  0x0012e293 (.ori 5 5 0x1),
   base  0x00533023 (.sd 6 5)]

theorem prefix_count : prefixRows.length = 51 := by decide +kernel

theorem prefix_end : finalPC entryPC prefixRows = fencePC := by decide +kernel

private theorem get_set (r : RegMap) (d j : Reg) (w : BitVec 64) :
    (r.set d w).get j = if j = 0#5 then 0#64 else if j = d then w else r.get j := by
  by_cases h : j = 0#5 <;> simp [RegMap.get, RegMap.set, h]

theorem prefix_checks (r : RegMap) : checks entryPC r prefixRows = true := by
  simp +decide only [prefixRows, checks, base, short, Row.npc, instrLen, Op.next, Op.valid,
    get_set, ite_true, ite_false]

theorem prefix_writes (r : RegMap) : writes entryPC r prefixRows = bootStores := by
  simp +decide only [prefixRows, writes, base, short, Row.npc, instrLen, Op.next, Op.writes,
    get_set, ite_true, ite_false, List.nil_append, List.cons_append]

/-- Only the temporary registers change. In particular the kernel still
has the handoff values of a0 and a1. -/
def fenceRegs (r : RegMap) : RegMap :=
  ((((r.set 5 0x20080801).set 6 0x80201ff8).set 7 0xff0).set 28 0x80204010).set 29 0x200000

theorem prefix_regs (r : RegMap) : finalRegs entryPC r prefixRows = fenceRegs r := by
  simp +decide only [prefixRows, finalRegs, base, short, Row.npc, instrLen, Op.next,
    get_set, ite_true, ite_false]
  funext i
  by_cases h5 : i = 5#5
  · subst i; simp +decide [RegMap.set, fenceRegs, entryPC]
  by_cases h6 : i = 6#5
  · subst i; simp +decide [RegMap.set, fenceRegs, entryPC]
  by_cases h7 : i = 7#5
  · subst i; simp +decide [RegMap.set, fenceRegs]
  by_cases h28 : i = 28#5
  · subst i; simp +decide [RegMap.set, fenceRegs, entryPC]
  by_cases h29 : i = 29#5
  · subst i; simp +decide [RegMap.set, fenceRegs]
  simp [RegMap.set, fenceRegs, h5, h6, h7, h28, h29]

/-- From the handoff to the first SFENCE.VMA. All five words in
`bootStores` are returned with full physical ownership. -/
theorem prefix_wp {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (cpu : CPU) (c : MConf) (r : RegMap)
    (hc : SConfBare (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (he : c.menvcfg = menvcfgS)
    (hbin : matchesELF img entryPC prefixRows = true) :
    block (GF := GF) img cpu c entryPC r prefixRows fencePC (fenceRegs r) bootStores := by
  have h := verify img cpu c hc hmie he entryPC r prefixRows hbin (prefix_checks r)
  rw [prefix_end, prefix_regs, prefix_writes] at h
  exact h

end M0.Bare
