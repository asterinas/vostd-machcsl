import M0.Runtime.Program
import M0.Runtime.Tail

/-! Before the first tree load, stack and read-only data suffice. Prove
that execution in that smaller bank gives identical results when the
DTB and the caller's other regions are put back into the memory list. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 8000000
set_option maxRecDepth 131072

def localBank : RamBank := ⟨initStackPA.toNat, initRoPA.toNat + initRoSize - initStackPA.toNat⟩

def localRun (p : Program) (pc : PAddr) (s : Early.State) : Nat → Option (PAddr × Early.State)
  | 0 => some (pc, s)
  | n+1 => do
    let piece ← p.lookup pc
    let xs ← piece.sites
    let q ← Early.run piece.pc s xs localBank
    localRun p q.1 q.2 n

structure Context where
  bank : RamBank
  blob : Span
  rest : Memory
  contains : localBank.Within bank
  above : localBank.limit ≤ blob.base.toNat

namespace Context

variable (c : Context)

def fill (x : Span) : Span := if x.len = 0 then c.blob else x
def memory (m : Memory) : Memory := m.map c.fill ++ c.rest
def expand (s : Early.State) : Early.State := ⟨s.regs, c.memory s.mem⟩

theorem legal {va : PAddr} {n : Nat} (h : Early.legal va n localBank = true) :
    Early.legal va n c.bank = true := by
  simp only [Early.legal, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, c.contains.contains h.2⟩

private theorem readOrWrite {va : PAddr} {n : Nat} {m m' : Memory}
    {v : Option (BitVec (8*n))} {w : BitVec (8*n)}
    (hn : 0 < n) (ha : Early.legal va n localBank = true)
    (h : access (physical va) n v m = some (w, m')) :
    access (physical va) n v (c.memory m) = some (w, c.memory m') := by
  simp only [Early.legal, Bool.and_eq_true, decide_eq_true_eq] at ha
  have top := ha.2.2
  have hi := c.above
  induction m generalizing m' with
  | nil => contradiction
  | cons x xs ih =>
    rw [access] at h
    change access _ _ _ (c.fill x :: c.memory xs) = _
    rw [access]
    by_cases hc : x.covers (physical va) n = true
    · rw [ite_eq_left hc] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hx : x.len ≠ 0 := by
        simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at hc
        omega
      have hx' : (x.set (physical va) n v).len ≠ 0 := by cases v <;> exact hx
      simp only [memory, List.map_cons, List.cons_append, fill, ite_eq_right hx, ite_eq_right hx',
        hc, ite_true]
    rw [ite_eq_right hc] at h
    have hf : ¬ (c.fill x).covers (physical va) n = true := by
      unfold fill
      split
      · simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq]
        omega
      exact hc
    rw [ite_eq_right hf]
    obtain ⟨⟨u, ys⟩, he, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [ih he]
    rfl

private theorem core (a : Action) (pc npc : PAddr) (r : RegMap) :
    a.compute pc npc r [] c.bank = a.compute pc npc r [] localBank := by
  cases a <;> simp only [Action.compute, withWord_eq, MachCSL.Block.lookup, Option.map_none, ite_self]

private theorem act {a : Act} {pc npc pf : PAddr} {s t : Early.State}
    (h : a.run pc npc s localBank = some (pf, t)) :
    a.run pc npc (c.expand s) c.bank = some (pf, c.expand t) := by
  cases a with
  | core op =>
    rw [Act.run] at h ⊢
    obtain ⟨⟨p, r⟩, he, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [expand, core, he, Option.map_some]
  | alu d op =>
    rw [Act.run] at h ⊢
    split at h
    · contradiction
    rename_i hd
    cases h
    rw [ite_eq_right hd]
    rfl
  | jump d k =>
    simp only [Act.run] at h ⊢
    by_cases hk : (pc + BitVec.signExtend 64 k).toNat % 2 = 0
    · rw [ite_eq_left hk] at h ⊢
      cases h
      split <;> rfl
    rw [ite_eq_right hk] at h
    contradiction
  | load op d rs k =>
    simp only [Act.run, Load.run, withWord_eq, applyWord_eq, expand] at h ⊢
    split at h
    · rename_i hl
      obtain ⟨hd, hl⟩ := (Bool.and_eq_true _ _).mp hl
      rw [hd, c.legal hl, Bool.and_self, ite_eq_left rfl]
      obtain ⟨_, inner, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨⟨v, m⟩, he, rfl⟩ := Option.map_eq_some_iff.mp inner
      rw [c.readOrWrite (by cases op <;> decide) hl he]
      rfl
    contradiction
  | store op rs rt k =>
    simp only [Act.run, Store.run, withWord_eq, applyWord_eq, expand] at h ⊢
    split at h
    · rename_i hl
      rw [ite_eq_left (c.legal hl)]
      obtain ⟨_, inner, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨⟨v, m⟩, he, rfl⟩ := Option.map_eq_some_iff.mp inner
      rw [c.readOrWrite (by cases op <;> decide) hl he]
      rfl
    contradiction

private theorem block {pc pf : PAddr} {s t : Early.State} {xs : List Site}
    (h : Early.run pc s xs localBank = some (pf, t)) :
    Early.run pc (c.expand s) xs c.bank = some (pf, c.expand t) := by
  induction xs generalizing pc s with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [Early.run] at h ⊢
    split at h
    · rename_i hx
      obtain ⟨⟨p, u⟩, hs, ht⟩ := Option.bind_eq_some_iff.mp h
      rw [ite_eq_left hx, c.act hs, Option.bind_some]
      exact ih ht
    contradiction

theorem run {program : Program} {pc pf : PAddr} {s t : Early.State} {n : Nat}
    (h : localRun program pc s n = some (pf, t)) :
    program.run c.bank pc (c.expand s) n = some (pf, c.expand t) := by
  induction n generalizing pc s with
  | zero => cases h; rfl
  | succ n ih =>
    rw [localRun] at h
    obtain ⟨piece, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨p, u⟩, hs, ht⟩ := Option.bind_eq_some_iff.mp h
    have ok := piece.agrees
    rw [hx] at ok
    rw [Program.run, Program.step, hi, Option.bind_some, ok, c.block hs, Option.bind_some]
    exact ih ht

end Context
end M0.Runtime.Node
