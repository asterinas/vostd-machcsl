import M0.Runtime.Reloc.Cut

/-! Restrict the existing symbolic interpreter to traces independent
of selected DTB payloads. Each instruction still uses
Reloc.act. An intersecting DTB load rejects the entire trace. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Hole where
  start : Nat
  size : Nat
  deriving Repr, DecidableEq

def Hole.outside (h : Hole) (j n : Nat) : Prop :=
  j + n ≤ h.start ∨ h.start + h.size ≤ j

instance (h : Hole) (j n : Nat) : Decidable (h.outside j n) := by
  unfold Hole.outside
  infer_instance

namespace Hole

/-! A property mask can contain many skipped payloads. Bound consecutive
groups of holes once so a read outside a group need not visit each field.
Correctness does not require sorted, disjoint or nonempty intervals. -/

private def lower : List Hole → Nat
  | [] => 2^64
  | p::ps => min p.start (lower ps)

private def upper : List Hole → Nat
  | [] => 0
  | p::ps => max (p.start+p.size) (upper ps)

private theorem bounds {p : Hole} {ps : List Hole} (mem : p ∈ ps) :
    lower ps ≤ p.start ∧ p.start+p.size ≤ upper ps := by
  induction ps with
  | nil => cases mem
  | cons x xs ih =>
    simp only [lower,upper]
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨Nat.min_le_left _ _,Nat.le_max_left _ _⟩
    obtain ⟨a,b⟩ := ih h
    exact ⟨Nat.le_trans (Nat.min_le_right _ _) a,Nat.le_trans b (Nat.le_max_right _ _)⟩

private def clear (i n : Nat) (ps : List Hole) : Nat → Bool
  | 0 => ps.all (fun p => decide (p.outside i n))
  | fuel+1 =>
    if i+n ≤ lower ps ∨ upper ps ≤ i then true
    else if ps.length ≤ 4 then ps.all (fun p => decide (p.outside i n))
    else
      let k := ps.length / 2
      clear i n (ps.take k) fuel && clear i n (ps.drop k) fuel

private theorem clear_iff (i n : Nat) (ps : List Hole) (fuel : Nat) :
    clear i n ps fuel = true ↔ ∀ p ∈ ps, p.outside i n := by
  induction fuel generalizing ps with
  | zero => simp [clear]
  | succ fuel ih =>
    rw [clear]
    split
    · rename_i valid
      refine iff_of_true rfl ?_
      intro p h
      obtain ⟨a,b⟩ := bounds h
      unfold outside
      omega
    split
    · simp
    simp only [Bool.and_eq_true,ih]
    exact (List.forall_mem_append (l₁ := ps.take (ps.length/2))
      (l₂ := ps.drop (ps.length/2))).symm.trans (by rw [List.take_append_drop])

/-- Fuel only limits the number of subdivisions. On exhaustion the
decision procedure falls back to checking all remaining holes. -/
def outsideAll (ps : List Hole) (i n : Nat) : Decidable (∀ p ∈ ps, p.outside i n) :=
  decidable_of_iff _ (clear_iff i n ps 7)

end Hole

/-- The RAM tuple and additional disjoint-from-reads payloads.
The payloads themselves need not be pairwise disjoint. -/
structure Mask where
  ram : Hole
  fields : List Hole

def Mask.outside (h : Mask) (j n : Nat) :=
  h.ram.outside j n ∧ ∀ p ∈ h.fields, p.outside j n

instance (h : Mask) (j n : Nat) : Decidable (h.outside j n) := by
  unfold Mask.outside
  letI := Hole.outsideAll h.fields j n
  infer_instance

theorem Mask.sub {h : Mask} {i n j : Nat} (ok : h.outside i n) (lt : j < n) :
    h.outside (i+j) 1 := by
  have sub (p : Hole) (a : p.outside i n) : p.outside (i+j) 1 := by
    unfold Hole.outside at *
    omega
  exact ⟨sub _ ok.1,fun p hp => sub _ (ok.2 p hp)⟩

def permits (h : Mask) (s : Model) : Act → Bool
  | .load op _ rs k =>
    match (s.regs.get rs).add (.lit (k.signExtend 64)) with
    | some (.ptr j) => decide (h.outside j.toNat op.width)
    | _ => true
  | _ => true

variable [Stack.Window]

def sites (h : Mask) (d : Data) (pc : PAddr) (s : Model) : List Site → Option (PAddr × Model)
  | [] => some (pc,s)
  | i :: xs =>
    if pc = i.pc ∧ permits h s i.act = true then
      (act d i.pc (i.row.npc i.pc) s i.act).bind fun q => sites h d q.1 q.2 xs
    else none

def step (h : Mask) (d : Data) (pc : PAddr) (s : Model) := do
  let b ← program.lookup pc
  let xs ← b.sites
  sites h d pc s xs

def run (h : Mask) (d : Data) (pc : PAddr) (s : Model) :
    Nat → Option (PAddr × Model)
  | 0 => some (pc,s)
  | n+1 => (step h d pc s).bind fun q => run h d q.1 q.2 n

def advance (h : Mask) (d : Data) (c : Cut) (n : Nat) : Option Cut :=
  (run h d c.pc c.model n).map fun (pc,s) => Cut.freeze pc s

end M0.Runtime.Reloc.Family
