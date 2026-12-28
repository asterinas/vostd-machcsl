import M0.Runtime.Replay

/-! Replay a PC-indexed program. The dispatch tree is untrusted. Even an
incorrect pivot cannot select a block with the wrong entry address.
Control flow follows the decoded jump and branch targets. -/

namespace M0.Runtime.Replay
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

inductive Program where
  | leaf (piece : Piece)
  | fork (pivot : PAddr) (lt ge : Program)

namespace Program

def rows : Program → Switch.Code
  | .leaf p => p.rows
  | .fork _ a b => a.rows ++ b.rows

def lookup (pc : PAddr) : Program → Option Piece
  | .leaf p => if pc = p.pc then some p else none
  | .fork pivot a b => if pc < pivot then a.lookup pc else b.lookup pc

theorem selected {p : Program} {pc : PAddr} {b : Piece} (h : p.lookup pc = some b) :
    pc = b.pc ∧ ∀ x ∈ b.rows, x ∈ p.rows := by
  induction p with
  | leaf a =>
    rw [lookup] at h
    split at h
    · cases Option.some.inj h
      exact ⟨by assumption, fun _ hx => hx⟩
    contradiction
  | fork pivot l r ihl ihr =>
    rw [lookup] at h
    split at h
    · obtain ⟨hp, hs⟩ := ihl h
      exact ⟨hp, fun x hx => List.mem_append_left _ (hs x hx)⟩
    obtain ⟨hp, hs⟩ := ihr h
    exact ⟨hp, fun x hx => List.mem_append_right _ (hs x hx)⟩

/-- Count completed blocks, including a retry loop as a single block.
A missing PC, failed load, or unsupported control transfer cannot certify
the next checkpoint. -/
def step (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) :=
  (p.lookup pc).bind fun b => b.run bank s

def run (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) :
    Nat → Option (PAddr × Early.State)
  | 0 => some (pc, s)
  | n+1 => (p.step bank pc s).bind fun q => p.run bank q.1 q.2 n

theorem run_add (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (m n : Nat) :
    p.run bank pc s (m + n) =
      (p.run bank pc s m).bind fun q => p.run bank q.1 q.2 n := by
  induction m generalizing pc s with
  | zero => rw [Nat.zero_add, run, Option.bind_some]
  | succ m ih =>
    rw [Nat.succ_add, run, run, Option.bind_assoc]
    exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem memberWindow (img : Image) {ys : Switch.Code} {x : PAddr × Bare.Row} (hx : x ∈ ys) :
    windows (GF := GF) img ys ⊢ imgBytes (phys x.1) 4 (img.word (phys x.1).toNat) := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨p, i⟩ := y
    rw [windows, MachCSL.Binary.windows]
    rcases List.mem_cons.mp hx with rfl | hm
    · iintro ⟨H, _⟩
      iexact H
    iintro ⟨_, H⟩
    iapply ih hm $$ H

theorem subsetWindows (img : Image) {xs ys : Switch.Code}
    (hs : ∀ x ∈ xs, x ∈ ys) :
    windows (GF := GF) img ys ⊢ windows img xs := by
  induction xs with
  | nil =>
    rw [windows, MachCSL.Binary.windows]
    iintro _
    iempintro
  | cons x xs ih =>
    rw [windows, MachCSL.Binary.windows]
    iintro #H
    isplit
    · iapply memberWindow (x := x) img (hs _ (.head _)) $$ H
    iapply ih (fun y hy => hs _ (.tail _ hy)) $$ H

theorem embedTransition {cpu : CPU} {c : MConf} {pc pf : PAddr} {K U P Q : IProp GF}
    {xs ys : Switch.Code} (h : Binary.transition phys K U cpu c pc P xs pf Q)
    (hs : ∀ x ∈ xs, x ∈ ys) :
    Binary.transition phys K U cpu c pc P ys pf Q := by
  intro img hy
  specialize h img (Early.codeOK_subset img hy hs)
  iintro ⟨Hw, H⟩
  iapply h
  iframe H
  iapply subsetWindows img hs $$ Hw

variable [CurCtx]

theorem embed {cpu : CPU} {c : MConf} {pc pf : PAddr} {P Q : IProp GF}
    {xs ys : Switch.Code} (h : path cpu c pc P xs pf Q) (hs : ∀ x ∈ xs, x ∈ ys) :
    path cpu c pc P ys pf Q :=
  embedTransition (K := T cpu) (U := T cpu) h hs

theorem sound [BootWindow] (p : Program) (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    {bank : RamBank} (within : bank.Within machine.ram)
    {pc pf : PAddr} {s t : Early.State} {n : Nat} (h : p.run bank pc s n = some (pf, t)) :
    path (GF := GF) cpu c pc (s.own cpu) p.rows pf (t.own cpu) := by
  induction n generalizing pc s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact embed (done cpu c _ _) (by simp)
  | succ n ih =>
    rw [run] at h
    obtain ⟨⟨pm, m⟩, first, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, found, took⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨rfl, inside⟩ := selected found
    refine embed ((b.sound cpu hc within took).append (ih rest)) ?_
    intro x hx
    exact (List.mem_append.mp hx).elim (inside x) id

end Program
end M0.Runtime.Replay
