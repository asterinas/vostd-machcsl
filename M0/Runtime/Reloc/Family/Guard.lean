import M0.Runtime.Reloc.Cut

/-! Restrict the existing symbolic interpreter to traces independent
of an interval of DTB payload bytes. Each instruction still uses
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

def permits (h : Hole) (s : Model) : Act → Bool
  | .load op _ rs k =>
    match (s.regs.get rs).add (.lit (k.signExtend 64)) with
    | some (.ptr j) => decide (h.outside j.toNat op.width)
    | _ => true
  | _ => true

variable [Stack.Window]

def sites (h : Hole) (d : Data) (pc : PAddr) (s : Model) : List Site → Option (PAddr × Model)
  | [] => some (pc,s)
  | i :: xs =>
    if pc = i.pc ∧ permits h s i.act = true then
      (act d i.pc (i.row.npc i.pc) s i.act).bind fun q => sites h d q.1 q.2 xs
    else none

def step (h : Hole) (d : Data) (pc : PAddr) (s : Model) := do
  let b ← program.lookup pc
  let xs ← b.sites
  sites h d pc s xs

def run (h : Hole) (d : Data) (pc : PAddr) (s : Model) :
    Nat → Option (PAddr × Model)
  | 0 => some (pc,s)
  | n+1 => (step h d pc s).bind fun q => run h d q.1 q.2 n

def advance (h : Hole) (d : Data) (c : Cut) (n : Nat) : Option Cut :=
  (run h d c.pc c.model n).map fun (pc,s) => Cut.freeze pc s

end M0.Runtime.Reloc.Family
