import M0.Runtime.Early.EarlyMemory
import M0.Boot.RustExec
import M0.Boot.PostFdt.PostFdtBlock

/-! Check and justify loads and stores through both Sv48 bootstrap
mappings. Failed checks return no transition. Each successful transition
has a MachCSL execution proof using exactly the corresponding Sail AST. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure State where
  regs : RegMap
  mem : Memory

def State.set (s : State) (d : Reg) (v : Addr) : State := {s with regs := s.regs.set d v}

def physical (va : Addr) : Addr :=
  if 0xffffffff80200000 ≤ va.toNat then phys va else physLinear va

def mapped (va : Addr) : Bool :=
  if 0xffffffff80200000 ≤ va.toNat then va.toNat < 0xffffffff80400000
  else 0xffff800000000000 ≤ va.toNat && va.toNat < 0xffff808000000000

def legal (va : Addr) (n : Nat) (bank : RamBank := bootMachine.ram) : Bool :=
  mapped va && va.toNat % n == 0 && (physical va).toNat % n == 0 && decide (bank.contains (physical va) n)

def effective (r : RegMap) (rs : Reg) (off : BitVec 12) : Addr :=
  r.get rs + BitVec.signExtend 64 off

inductive Load where | lb | lbu | lh | lhu | lw | lwu | ld
inductive Store where | sb | sh | sw | sd

def Load.width : Load → Nat
  | .lb | .lbu => 1
  | .lh | .lhu => 2
  | .lw | .lwu => 4
  | .ld => 8

def Load.unsigned : Load → Bool
  | .lbu | .lhu | .lwu => true
  | _ => false

def Load.extend : (op : Load) → BitVec (8 * op.width) → Addr
  | .lb, x => BitVec.signExtend 64 x
  | .lbu, x => BitVec.setWidth 64 x
  | .lh, x => BitVec.signExtend 64 x
  | .lhu, x => BitVec.setWidth 64 x
  | .lw, x => BitVec.signExtend 64 x
  | .lwu, x => BitVec.setWidth 64 x
  | .ld, x => x

def Load.ast (op : Load) (d rs : Reg) (off : BitVec 12) : instruction :=
  .LOAD (off, .Regidx rs, .Regidx d, op.unsigned, op.width)

def Load.run (op : Load) (d rs : Reg) (off : BitVec 12) (s : State)
    (bank : RamBank := bootMachine.ram) : Option State :=
  withWord (applyWord (· + ·) (s.regs.get rs) (BitVec.signExtend 64 off)) fun va =>
  if d != 0#5 && legal va op.width bank then
    (access (physical va) op.width none s.mem).map fun (v, m) =>
      ⟨s.regs.set d (op.extend v), m⟩
  else none

def Store.width : Store → Nat
  | .sb => 1
  | .sh => 2
  | .sw => 4
  | .sd => 8

def Store.value : (op : Store) → Addr → BitVec (8 * op.width)
  | .sb, x => BitVec.extractLsb' 0 8 x
  | .sh, x => BitVec.extractLsb' 0 16 x
  | .sw, x => BitVec.extractLsb' 0 32 x
  | .sd, x => x

def Store.ast (op : Store) (rs rt : Reg) (off : BitVec 12) : instruction :=
  .STORE (off, .Regidx rt, .Regidx rs, op.width)

def Store.run (op : Store) (rs rt : Reg) (off : BitVec 12) (s : State)
    (bank : RamBank := bootMachine.ram) : Option State :=
  withWord (applyWord (· + ·) (s.regs.get rs) (BitVec.signExtend 64 off)) fun va =>
  if legal va op.width bank then
    (access (physical va) op.width (some (op.value (s.regs.get rt))) s.mem).map fun (_, m) =>
      ⟨s.regs, m⟩
  else none

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def State.own (cpu : CPU) (s : State) : IProp GF := iprop(gprFile cpu s.regs ∗ owns s.mem)

def Retires (cpu : CPU) (c : MConf) (i : instruction) (pc npc pf : Addr) (s t : State)
    (K : IProp GF := T cpu) : Prop :=
  execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
    iprop(K ∗ s.own cpu) iprop(K ∗ t.own cpu)

theorem translationWith {cpu : CPU} {c : MConf} {K : IProp GF} (access : Access cpu c K)
    (va : Addr) (hm : mapped va = true) (acc : MemoryAccessType mem_payload) (ha : kernelAccess acc) :
    transSpecA cpu c K va acc (physical va) := by
  apply access.dataTranslation va _ acc ha
  unfold mapped at hm
  split at hm
  · exact Or.inl ⟨‹_›, of_decide_eq_true hm⟩
  · exact Or.inr (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hm)

theorem translation [BootWindow] (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (va : Addr)
    (hm : mapped va = true) (acc : MemoryAccessType mem_payload) (ha : kernelAccess acc) :
    transSpecA cpu c (T (GF := GF) cpu) va acc (physical va) :=
  translationWith (Access.boot cpu hc) va hm acc ha

theorem Load.soundWith [BootWindow] {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    {K : IProp GF} (access : Access cpu c K)
    (pc npc : Addr) (op : Load) (d rs : Reg) (off : BitVec 12) (s t : State)
    (h : op.run d rs off s bank = some t) :
    Retires (GF := GF) cpu c (op.ast d rs off) pc npc npc s t K := by
  unfold Load.run at h
  rw [withWord_eq, applyWord_eq] at h
  split at h
  case isFalse => contradiction
  rename_i hv
  simp only [legal, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨hd, ⟨⟨hm, hal⟩, hp⟩, hbank⟩ := hv
  have hram := within.contains hbank
  have ht := translationWith access _ hm (.Load .Data) (Or.inr (Or.inl rfl))
  obtain ⟨⟨v, m'⟩, hmem, rfl⟩ := Option.map_eq_some_iff.mp h
  have hacc := access_own (GF := GF) hmem
  cases op with
  | lb =>
    exact (execSpecF_lbMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off d rs hd s.regs _ (DFrac.own 1) v hram ht).memAccess hacc
  | lbu =>
    exact (execSpecF_lbuMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off d rs hd s.regs _ (DFrac.own 1) v hram ht).memAccess hacc
  | lh =>
    exact (execSpecF_lhMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off d rs hd s.regs _ (DFrac.own 1) v hal hram hp ht).memAccess hacc
  | lhu =>
    exact (execSpecF_lhuMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off d rs hd s.regs _ (DFrac.own 1) v hal hram hp ht).memAccess hacc
  | lw =>
    exact (execSpecF_lwMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off d rs hd s.regs _ (DFrac.own 1) v hal hram hp ht).memAccess hacc
  | lwu =>
    exact (execSpecF_lwuMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off d rs hd s.regs _ (DFrac.own 1) v hal hram hp ht).memAccess hacc
  | ld =>
    exact (execSpecF_ldMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off d rs hd s.regs _ (DFrac.own 1) v hal hram hp ht).memAccess hacc

theorem Load.sound [BootWindow] {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc npc : Addr) (op : Load) (d rs : Reg) (off : BitVec 12) (s t : State)
    (h : op.run d rs off s bank = some t) :
    Retires (GF := GF) cpu c (op.ast d rs off) pc npc npc s t :=
  op.soundWith within cpu c hc (Access.boot cpu hc) pc npc d rs off s t h

theorem Store.soundWith [BootWindow] {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    {K : IProp GF} (access : Access cpu c K)
    (pc npc : Addr) (op : Store) (rs rt : Reg) (off : BitVec 12) (s t : State)
    (h : op.run rs rt off s bank = some t) :
    Retires (GF := GF) cpu c (op.ast rs rt off) pc npc npc s t K := by
  unfold Store.run at h
  rw [withWord_eq, applyWord_eq] at h
  split at h
  case isFalse => contradiction
  rename_i hv
  simp only [legal, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hm, hal⟩, hp⟩, hbank⟩ := hv
  have hram := within.contains hbank
  have ht := translationWith access _ hm (.Store .Data) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨⟨v, m'⟩, hmem, rfl⟩ := Option.map_eq_some_iff.mp h
  have hacc := access_own (GF := GF) hmem
  cases op with
  | sb =>
    exact (execSpecF_sbMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off rs rt s.regs _ v hram ht).memAccess hacc
  | sh =>
    exact (execSpecF_shMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off rs rt s.regs _ v hal hram hp ht).memAccess hacc
  | sw =>
    exact (execSpecF_swMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off rs rt s.regs _ v hal hram hp ht).memAccess hacc
  | sd =>
    exact (execSpecF_sdMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc off rs rt s.regs _ v hal hram hp ht).memAccess hacc

theorem Store.sound [BootWindow] {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc npc : Addr) (op : Store) (rs rt : Reg) (off : BitVec 12) (s t : State)
    (h : op.run rs rt off s bank = some t) :
    Retires (GF := GF) cpu c (op.ast rs rt off) pc npc npc s t :=
  op.soundWith within cpu c hc (Access.boot cpu hc) pc npc rs rt off s t h

end M0.Early
