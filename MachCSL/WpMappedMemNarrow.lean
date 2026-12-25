import MachCSL.WpMappedMem64
import MachCSL.WpSmodeFrame12b

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `lb` through a translation that holds the context token. -/
theorem execSpecF_lbMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (dq' : DFrac) (v : BitVec 8)
    (hram : inRam pa 1)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Load mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 1)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 1 dq' v)
      iprop(T ∗ gprFile cpu (RegMap.set R rd (BitVec.signExtend 64 v)) ∗ bytesPointsTo pa 1 dq' v) := by
  have hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 1 = 0 := Nat.mod_one _
  have halp : pa.toNat % 1 = 0 := Nat.mod_one _
  mapped_load_proof swp_checked_mem_read_load1_S 1
    (split_on_page_boundary_1 (RegMap.get R rs1 + BitVec.signExtend 64 imm))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `sw` through a translation that holds the context token. -/
theorem execSpecF_swMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5) (R : RegMap)
    (pa : BitVec 64) (old : BitVec 32)
    (hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 4 = 0) (hram : inRam pa 4) (halp : pa.toNat % 4 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Store mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 4)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 4 (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 4 (DFrac.own 1) (BitVec.extractLsb' 0 32 (RegMap.get R rs2))) := by
  mapped_store_proof swp_checked_mem_write_store4_S 4
    (split_on_page_boundary_4 (RegMap.get R rs1 + BitVec.signExtend 64 imm) hal)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `lbu` through a translation that holds the context token. -/
theorem execSpecF_lbuMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (dq' : DFrac) (v : BitVec 8)
    (hram : inRam pa 1)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Load mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, true, 1)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 1 dq' v)
      iprop(T ∗ gprFile cpu (RegMap.set R rd (BitVec.setWidth 64 v)) ∗ bytesPointsTo pa 1 dq' v) := by
  have hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 1 = 0 := Nat.mod_one _
  have halp : pa.toNat % 1 = 0 := Nat.mod_one _
  mapped_load_proof swp_checked_mem_read_load1_S 1
    (split_on_page_boundary_1 (RegMap.get R rs1 + BitVec.signExtend 64 imm))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `lw` through a translation that holds the context token. -/
theorem execSpecF_lwMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (dq' : DFrac) (v : BitVec 32)
    (hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 4 = 0) (hram : inRam pa 4) (halp : pa.toNat % 4 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Load mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 4)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 4 dq' v)
      iprop(T ∗ gprFile cpu (RegMap.set R rd (BitVec.signExtend 64 v)) ∗ bytesPointsTo pa 4 dq' v) := by
  mapped_load_proof swp_checked_mem_read_load4_S 4
    (split_on_page_boundary_4 (RegMap.get R rs1 + BitVec.signExtend 64 imm) hal)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `lwu` through a translation that holds the context token. -/
theorem execSpecF_lwuMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (dq' : DFrac) (v : BitVec 32)
    (hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 4 = 0) (hram : inRam pa 4) (halp : pa.toNat % 4 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Load mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, true, 4)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 4 dq' v)
      iprop(T ∗ gprFile cpu (RegMap.set R rd (BitVec.setWidth 64 v)) ∗ bytesPointsTo pa 4 dq' v) := by
  mapped_load_proof swp_checked_mem_read_load4_S 4
    (split_on_page_boundary_4 (RegMap.get R rs1 + BitVec.signExtend 64 imm) hal)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `lh` through a translation that holds the context token. -/
theorem execSpecF_lhMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (dq' : DFrac) (v : BitVec 16)
    (hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 2 = 0) (hram : inRam pa 2) (halp : pa.toNat % 2 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Load mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 2)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 2 dq' v)
      iprop(T ∗ gprFile cpu (RegMap.set R rd (BitVec.signExtend 64 v)) ∗ bytesPointsTo pa 2 dq' v) := by
  mapped_load_proof swp_checked_mem_read_load2_S 2
    (split_on_page_boundary_2 (RegMap.get R rs1 + BitVec.signExtend 64 imm) hal)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `lhu` through a translation that holds the context token. -/
theorem execSpecF_lhuMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (dq' : DFrac) (v : BitVec 16)
    (hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 2 = 0) (hram : inRam pa 2) (halp : pa.toNat % 2 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Load mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, true, 2)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 2 dq' v)
      iprop(T ∗ gprFile cpu (RegMap.set R rd (BitVec.setWidth 64 v)) ∗ bytesPointsTo pa 2 dq' v) := by
  mapped_load_proof swp_checked_mem_read_load2_S 2
    (split_on_page_boundary_2 (RegMap.get R rs1 + BitVec.signExtend 64 imm) hal)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `sh` through a translation that holds the context token. -/
theorem execSpecF_shMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5) (R : RegMap)
    (pa : BitVec 64) (old : BitVec 16)
    (hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 2 = 0) (hram : inRam pa 2) (halp : pa.toNat % 2 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Store mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 2)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 2 (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 2 (DFrac.own 1) (BitVec.extractLsb' 0 16 (RegMap.get R rs2))) := by
  mapped_store_proof swp_checked_mem_write_store2_S 2
    (split_on_page_boundary_2 (RegMap.get R rs1 + BitVec.signExtend 64 imm) hal)

end MachCSL
