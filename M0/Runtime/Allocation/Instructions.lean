import M0.Runtime.Allocation.Fields
import M0.Runtime.LinkedProgram

/-! Primitive transitions used to evaluate actual decoded program blocks
at arbitrary memory placements. All memory facts mention the same list
of spans as program.run. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def suffixRun (piece : Replay.Piece) (skip : Nat) (bank : RamBank) (q : PAddr × State) :=
  Early.run q.1 q.2 ((piece.sites.getD []).drop skip) bank

theorem transfer {bank : RamBank} {pc npc : PAddr} {s t : State} {n : Nat}
    (first : program.run bank pc s n = some (npc,t))
    {pf : PAddr} {u : State} {k : Nat}
    (rest : program.run bank npc t k = some (pf,u)) :
    program.run bank pc s (n+k) = some (pf,u) := by
  rw [Replay.Program.run_add, first]
  exact rest

theorem first {bank : RamBank} {pc npc : PAddr} {s t : State}
    (one : program.step bank pc s = some (npc,t))
    {pf : PAddr} {u : State} {k : Nat}
    (rest : program.run bank npc t k = some (pf,u)) :
    program.run bank pc s (k+1) = some (pf,u) := by
  rw [Replay.Program.run, one]
  exact rest

theorem load {r : RegMap} {m : Memory} {va a : PAddr} {bank : RamBank} {pc npc : PAddr}
    {op : Load} {d rs : Reg} {k : BitVec 12} {v : BitVec (8*op.width)}
    (addr : r.get rs + BitVec.signExtend 64 k = va)
    (physical : Early.physical va = a) (ok : legal va op.width bank = true)
    (h : Word m a op.width v) (reg : d ≠ 0) :
    Act.run pc npc ⟨r,m⟩ (.load op d rs k) bank =
      some (npc, ⟨r.set d (op.extend v),m⟩) := by
  unfold Word at h
  simp only [Act.run, Load.run, withWord_eq, applyWord_eq, addr, physical, ok,
    show (d != 0#5) = true from bne_iff_ne.mpr reg, Bool.true_and, ite_true, h, Option.map_some]

theorem store {r : RegMap} {m : Memory} {va a : PAddr} {bank : RamBank} {pc npc : PAddr}
    {op : Store} {rs rt : Reg} {k : BitVec 12}
    (addr : r.get rs + BitVec.signExtend 64 k = va)
    (physical : Early.physical va = a) (ok : legal va op.width bank = true)
    (h : Has m a op.width) :
    Act.run pc npc ⟨r,m⟩ (.store op rs rt k) bank =
      some (npc, ⟨r, put a op.width (op.value (r.get rt)) m⟩) := by
  obtain ⟨_,h⟩ := h
  simp only [Act.run, Store.run, withWord_eq, applyWord_eq, addr, physical, ok,
    ite_true, write_ok h, Option.map_some]

theorem Plan.image {b : BootConfig} (p : Plan b) : imageBank.Within b.ram := by
  have bot : b.ram.base < 0x80200000 := p.layout.before
  have top : 0x80290000 < b.dtbStart := p.layout.gap
  exact ⟨Nat.le_of_lt bot, Nat.le_of_lt (Nat.lt_trans top p.top.1)⟩

theorem imageLegal {bank : RamBank} (p : imageBank.Within bank) (a : PAddr) (n : Nat)
    (h : Early.legal a n imageBank = true := by decide +kernel) : Early.legal a n bank = true := by
  simp only [Early.legal, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, p.contains h.2⟩

theorem Plan.legal {b : BootConfig} (p : Plan b) (a : PAddr) (n : Nat)
    (h : Early.legal a n imageBank = true := by decide +kernel) : Early.legal a n b.ram = true :=
  imageLegal p.image a n h

end M0.Runtime.Allocation
