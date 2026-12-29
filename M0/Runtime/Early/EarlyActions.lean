import M0.Runtime.Early.EarlyAccess
import MachCSL.WpSmodeSltu
import MachCSL.WpSmodeLh
import MachCSL.WpMulHigh
import MachCSL.WpSmodeAlu2
import MachCSL.WpSmodeAlu4
import MachCSL.WpSmodeFrame12b

/-! Integer and control operations used while parsing the device tree.
Core arithmetic, fences and indirect calls reuse the checked register
semantics of the simpler doubleword block checker. -/

namespace M0.Early

open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

inductive IntegerOp where
  | sltu (s t : Reg)
  | sltiu (s : Reg) (k : BitVec 12)
  | addiw (s : Reg) (k : BitVec 12)
  | slliw (s : Reg) (k : Reg)
  | srliw (s : Reg) (k : Reg)
  | srl (s t : Reg)
  | srai (s : Reg) (k : BitVec 6)
  | addw (s t : Reg)
  | subw (s t : Reg)
  | mul (s t : Reg)
  | mulhu (s t : Reg)
  | xori (s : Reg) (k : BitVec 12)
  | sllw (s t : Reg)

def IntegerOp.ast (d : Reg) : IntegerOp → instruction
  | .sltu s t => .RTYPE (.Regidx t, .Regidx s, .Regidx d, .SLTU)
  | .sltiu s k => .ITYPE (k, .Regidx s, .Regidx d, .SLTIU)
  | .addiw s k => .ADDIW (k, .Regidx s, .Regidx d)
  | .slliw s k => .SHIFTIWOP (k, .Regidx s, .Regidx d, .SLLIW)
  | .srliw s k => .SHIFTIWOP (k, .Regidx s, .Regidx d, .SRLIW)
  | .srl s t => .RTYPE (.Regidx t, .Regidx s, .Regidx d, .SRL)
  | .srai s k => .SHIFTIOP (k, .Regidx s, .Regidx d, .SRAI)
  | .addw s t => .RTYPEW (.Regidx t, .Regidx s, .Regidx d, .ADDW)
  | .subw s t => .RTYPEW (.Regidx t, .Regidx s, .Regidx d, .SUBW)
  | .mul s t => .MUL (.Regidx t, .Regidx s, .Regidx d,
      { signed_rs1 := .Signed, signed_rs2 := .Signed, result_part := .Low })
  | .mulhu s t => .MUL (.Regidx t, .Regidx s, .Regidx d,
      { signed_rs1 := .Unsigned, signed_rs2 := .Unsigned, result_part := .High })
  | .sllw s t => .RTYPEW (.Regidx t, .Regidx s, .Regidx d, .SLLW)
  | .xori s k => .ITYPE (k, .Regidx s, .Regidx d, .XORI)

def IntegerOp.value (r : RegMap) : IntegerOp → Addr
  | .sltu s t => if (r.get s).ult (r.get t) then 1 else 0
  | .sltiu s k => if (r.get s).ult (BitVec.signExtend 64 k) then 1 else 0
  | .addiw s k => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get s + BitVec.signExtend 64 k))
  | .slliw s k => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get s) <<< k.toNat)
  | .srliw s k => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get s) >>> k.toNat)
  | .srl s t => r.get s >>> Sail.BitVec.extractLsb (r.get t) 5 0
  | .srai s k => shift_bits_right_arith (r.get s) k
  | .addw s t => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get s) + BitVec.extractLsb' 0 32 (r.get t))
  | .subw s t => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get s) - BitVec.extractLsb' 0 32 (r.get t))
  | .mul s t => r.get s * r.get t
  | .mulhu s t => mult_to_bits_half .Unsigned .Unsigned (r.get s) (r.get t) .High
  | .sllw s t => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get s) <<< ((r.get t).toNat % 32))
  | .xori s k => r.get s ^^^ BitVec.signExtend 64 k

inductive Act where
  | core (a : Mapped.Action)
  | alu (d : Reg) (op : IntegerOp)
  | load (op : Load) (d s : Reg) (k : BitVec 12)
  | store (op : Store) (s t : Reg) (k : BitVec 12)
  | jump (d : Reg) (k : BitVec 21)

def Act.ast : Act → instruction
  | .core a => a.ast
  | .alu d op => op.ast d
  | .load op d s k => op.ast d s k
  | .store op s t k => op.ast s t k
  | .jump d k => .JAL (k, .Regidx d)

def Act.run (pc npc : Addr) (s : State) (a : Act) (bank : RamBank := bootMachine.ram) :
    Option (Addr × State) := match a with
  | .core a => (a.compute pc npc s.regs [] bank).map fun (pf, t) => (pf, ⟨t.regs, s.mem⟩)
  | .alu d op => if d = 0#5 then none else some (npc, s.set d (op.value s.regs))
  | .load op d rs k => (op.run d rs k s bank).map fun t => (npc, t)
  | .store op rs t k => (op.run rs t k s bank).map fun t => (npc, t)
  | .jump d k =>
    let pf := pc + BitVec.signExtend 64 k
    if pf.toNat % 2 = 0 then some (pf, if d = 0#5 then s else s.set d npc)
    else none

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem IntegerOp.sound (cpu : CPU) (c : MConf) (pc npc : Addr) (s : State) (d : Reg)
    (hd : d ≠ 0#5) (op : IntegerOp) (K : IProp GF := T cpu) :
    Retires (GF := GF) cpu c (op.ast d) pc npc npc s (s.set d (op.value s.regs)) K := by
  cases op with
  | sltu a b => exact ((execSpecF_sltu cpu _ c pc npc d a b hd s.regs).frame _).frameL _
  | sltiu a k => exact ((execSpecF_sltiu cpu _ c pc npc k d a hd s.regs).frame _).frameL _
  | addiw a k => exact ((execSpecF_addiw cpu _ c pc npc k d a hd s.regs).frame _).frameL _
  | slliw a k => exact ((execSpecF_slliw cpu _ c pc npc k d a hd s.regs).frame _).frameL _
  | srliw a k => exact ((execSpecF_srliw cpu _ c pc npc k d a hd s.regs).frame _).frameL _
  | srl a b => exact ((execSpecF_srl cpu _ c pc npc d a b hd s.regs).frame _).frameL _
  | srai a k => exact ((execSpecF_srai cpu _ c pc npc k d a hd s.regs).frame _).frameL _
  | addw a b => exact ((execSpecF_addw cpu _ c pc npc d a b hd s.regs).frame _).frameL _
  | sllw a b => exact ((execSpecF_sllw cpu _ c pc npc d a b hd s.regs).frame _).frameL _
  | subw a b => exact ((execSpecF_subw cpu _ c pc npc d a b hd s.regs).frame _).frameL _
  | mul a b => exact ((execSpecF_mul cpu _ c pc npc d a b hd s.regs).frame _).frameL _
  | mulhu a b => exact ((execSpecF_mulhu cpu _ c pc npc d a b hd s.regs).frame _).frameL _
  | xori a k => exact ((execSpecF_xori cpu _ c pc npc k d a hd s.regs).frame _).frameL _

theorem Act.soundWith [BootWindow] {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    {K : IProp GF} (access : Access cpu c K)
    (pc npc : Addr) (s : State) (a : Act) (pf : Addr) (t : State)
    (h : a.run pc npc s bank = some (pf, t)) :
    Retires (GF := GF) cpu c a.ast pc npc pf s t K := by
  cases a with
  | core a =>
    rw [run] at h
    obtain ⟨⟨p, q⟩, ha, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hstep := Mapped.Action.soundWith within cpu c hc access pc npc s.regs [] a p q ha
    unfold Block.State.own at hstep
    refine hstep.memAccess ?_
    rw [Block.cells]
    iintro H
    isplitr [H]
    · iempintro
    iintro _
    iexact H
  | alu d op =>
    rw [run] at h
    split at h
    · contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact op.sound cpu c pc npc s d hd K
  | load op d rs k =>
    rw [run] at h
    obtain ⟨u, hv, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact op.soundWith within cpu c hc access pc npc d rs k s _ hv
  | store op rs rt k =>
    rw [run] at h
    obtain ⟨u, hv, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact op.soundWith within cpu c hc access pc npc rs rt k s _ hv
  | jump d k =>
    rw [run] at h
    dsimp only at h
    split at h
    case isFalse => contradiction
    rename_i ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    split
    · rename_i hd
      subst d
      exact ((execSpecF_j cpu _ c pc npc k s.regs ht).frame _).frameL _
    · rename_i hd
      exact ((execSpecF_jal cpu _ c pc npc k d hd s.regs ht).frame _).frameL _

theorem Act.sound [BootWindow] {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc npc : Addr) (s : State) (a : Act) (pf : Addr) (t : State)
    (h : a.run pc npc s bank = some (pf, t)) :
    Retires (GF := GF) cpu c a.ast pc npc pf s t :=
  a.soundWith within cpu c hc (Access.boot cpu hc) pc npc s pf t h

end M0.Early
