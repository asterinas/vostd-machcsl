import M0.Runtime.Early.EarlyObserve

/-! Reduce a fixed sequence of decoded instructions while leaving
selected branch comparisons symbolic. All other operations use the
existing Early interpreter. The proof checks every branch destination
and both the entry and exit PCs against the same sequence. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace Conditions

private def branch (i : Site) (dest : Addr) (s : Early.State) : Option Prop :=
  match i.act with
  | .core (.simple (.branch b l r imm)) =>
    let target := i.pc + BitVec.signExtend 64 imm
    if l ≠ 0 ∧ target.toNat % 2 = 0 then
      let test := bcond b (s.regs.get l) (s.regs.get r)
      if dest = target then some (test = true)
      else if dest = i.row.npc i.pc then some (test = false)
      else none
    else none
  | _ => none

private theorem branch_sound {bank : RamBank} {i : Site} {dest : Addr} {s : Early.State} {P : Prop}
    (h : branch i dest s = some P) (hp : P) :
    i.act.run i.pc (i.row.npc i.pc) s bank = some (dest,s) := by
  unfold branch at h
  split at h
  case h_2 => contradiction
  rename_i b l r imm eq
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i good
  simp only [eq, Act.run, Action.compute, computeSimple, ite_eq_left good, withWord_eq]
  split at h
  · rename_i hd
    obtain rfl := Option.some.inj h
    rw [hd, hp]
    rfl
  split at h
  · rename_i hd
    obtain rfl := Option.some.inj h
    rw [hd, hp]
    rfl
  contradiction

private def expectedPC (final : Addr) : List Site → Addr
  | [] => final
  | j :: _ => j.pc

def obligationsIn (bank : RamBank) (pick : Addr → Bool) (endPC : Addr) (post : Early.State → Prop)
    (pc : Addr) (s : Early.State) : List Site → Prop
  | [] => if pc = endPC then post s else False
  | i :: rest =>
    if pc = i.pc then
      match if pick i.pc then branch i (expectedPC endPC rest) s else none with
      | some P => P ∧ obligationsIn bank pick endPC post (expectedPC endPC rest) s rest
      | none =>
        match i.act.run i.pc (i.row.npc i.pc) s bank with
        | some (pf,t) => obligationsIn bank pick endPC post pf t rest
        | none => False
    else False

theorem soundIn {bank : RamBank} {pick : Addr → Bool} {endPC pc : Addr} {post : Early.State → Prop}
    {s : Early.State} {xs : List Site} (h : obligationsIn bank pick endPC post pc s xs) :
    ∃ t, Early.run pc s xs bank = some (endPC,t) ∧ post t := by
  induction xs generalizing pc s with
  | nil =>
    rw [obligationsIn] at h
    split at h
    · next he => exact ⟨s,by rw [he];rfl,h⟩
    contradiction
  | cons i rest ih =>
    rw [obligationsIn] at h
    split at h
    case isFalse => contradiction
    next he =>
      rw [Early.run, ite_eq_left he]
      split at h
      · rename_i P choice
        split at choice
        case isFalse => contradiction
        rw [branch_sound (bank := bank) choice h.1]
        exact ih h.2
      · split at h
        · rename_i pf t hop
          rw [hop]
          exact ih h
        contradiction

abbrev obligations := obligationsIn bootMachine.ram

theorem sound {pick : Addr → Bool} {endPC pc : Addr} {post : Early.State → Prop}
    {s : Early.State} {xs : List Site} (h : obligations pick endPC post pc s xs) :
    ∃ t, Early.run pc s xs = some (endPC,t) ∧ post t :=
  soundIn h

theorem observe {α : Type} {pick : Addr → Bool} {endPC pc : Addr}
    {s : Early.State} {xs : List Site} {check : Early.State → Option α} {value : α}
    (h : obligations pick endPC (fun t => check t = some value) pc s xs) :
    Early.observe pc s xs endPC check = some value := by
  obtain ⟨t,ht,hp⟩ := sound h
  rw [Early.observe, ht]
  exact (ite_eq_left (checkWord_eq _ _ |>.mpr rfl)).trans hp

/-- A doubleword passed through a little-endian memory slot. -/
def pack (x : Addr) : Addr := Early.read (nthByte (n := 8) x) 0 8

theorem pack_eq (x : Addr) : pack x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := nth_read (nthByte (n := 8) x) 0 8 (i / 8) (by omega)
  have eq := congrArg (fun v => v.getLsbD (i % 8)) h
  simp only [Nat.zero_add, nthByte, BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega,
    decide_true, Bool.true_and, show 8 * (i/8) + i%8 = i by omega] at eq
  exact eq

end Conditions
end M0.Runtime.Geometry
