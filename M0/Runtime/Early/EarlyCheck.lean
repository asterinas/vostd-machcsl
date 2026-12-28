import M0.Runtime.Early.EarlyActions

/-! A certificate is a sequence of physical code windows together with
checked operands. Each row carries an independent Sail decoder proof.
The dynamic check must reach each supplied PC using the previous
transition, including taken branches and indirect calls. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

structure Site where
  pc : Addr
  act : Act
  row : Row
  decoded : row.op.ast = act.ast
  fetch : fetchOK pc

def site (pc : Addr) (act : Act) (row : Row)
    (decoded : row.op.ast = act.ast := by rfl) (fetch : fetchOK pc := by decide +kernel) : Site :=
  ⟨pc, act, row, decoded, fetch⟩

def code (xs : List Site) : Switch.Code := xs.map fun i => (i.pc, i.row)

def run (pc : Addr) (s : State) (sites : List Site) (bank : RamBank := bootMachine.ram) :
    Option (Addr × State) := match sites with
  | [] => some (pc, s)
  | i :: xs =>
    if pc = i.pc then
      (i.act.run i.pc (i.row.npc i.pc) s bank).bind fun q => run q.1 q.2 xs bank
    else none

def valid (pc : Addr) (s : State) (xs : List Site) (pf : Addr) : Bool :=
  match run pc s xs with
  | some (a, _) => withWord a fun v => v == pf
  | none => false

def finish (pc : Addr) (s : State) (xs : List Site) : State :=
  ((run pc s xs).getD (pc, s)).2

section
variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem run_pathWith [BootWindow] {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    {K : IProp GF} (access : Access cpu c K)
    (pc : Addr) (s : State) (xs : List Site) (pf : Addr) (t : State)
    (h : run pc s xs bank = some (pf, t)) :
    Binary.path phys K cpu c pc (s.own cpu) (code xs) pf (t.own cpu) := by
  induction xs generalizing pc s with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Binary.done cpu c pc _
  | cons i xs ih =>
    rw [run] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    subst pc
    obtain ⟨⟨p, u⟩, hu, ht⟩ := Option.bind_eq_some_iff.mp h
    have he := i.act.soundWith within cpu c hc access i.pc (i.row.npc i.pc) s p u hu
    rw [← i.decoded] at he
    have hf : CodeRange i.pc 4 := ⟨i.fetch.2.1, i.fetch.2.2.2.1, i.fetch.2.2.2.2⟩
    exact access.step hc he (ih p u ht) (hf.start (by decide))

theorem run_pathIn [BootWindow] {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc : Addr) (s : State) (xs : List Site) (pf : Addr) (t : State)
    (h : run pc s xs bank = some (pf, t)) :
    path (GF := GF) cpu c pc (s.own cpu) (code xs) pf (t.own cpu) :=
  run_pathWith within cpu c hc (Access.boot cpu hc) pc s xs pf t h

end

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem run_path (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc : Addr) (s : State) (xs : List Site) (pf : Addr) (t : State)
    (h : run pc s xs = some (pf, t)) :
    path (GF := GF) cpu c pc (s.own cpu) (code xs) pf (t.own cpu) := by
  exact run_pathIn (bank := bootMachine.ram) ⟨by decide, by decide⟩ cpu c hc pc s xs pf t h

theorem certify (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc : Addr) (s : State) (xs : List Site) (pf : Addr)
    (h : valid pc s xs pf = true) :
    path (GF := GF) cpu c pc (s.own cpu) (code xs) pf ((finish pc s xs).own cpu) := by
  unfold valid at h
  cases he : run pc s xs with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨p, t⟩ := p
    simp only [he, withWord_eq, beq_iff_eq] at h
    subst pf
    unfold finish
    rw [he]
    exact run_path cpu c hc pc s xs p t he

end M0.Early
