import M0.Certificates.Checks.ISA.Checked
import M0.Certificates.Checks.Instance

/-! Reuse a symbolic ISA segment at a concrete slot. The start cut,
masked loads, count, and returned cut agree with Family.advance.
Other launches can keep the original cut-by-cut checker. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

inductive Arm where
  | inspect | disabled | resume
  deriving DecidableEq

def Arm.segment (f : Form) : Arm → Segment
  | .inspect => probe
  | .disabled => skip f
  | .resume => back f

theorem Arm.checked (a : Arm) (f : Form) : (a.segment f).checked = true := by
  cases a
  · exact probeChecked
  · exact skipChecked f
  · exact backChecked f

def formAt (dt : File) (base : Nat) : Form :=
  if dt.byte (base+9) = 0 then .one else if dt.byte (base+10) = 0 then .two else .three

/-- On the extension branch a1 points to status. On return from
the probe s8 points to the beginning of the ISA string. The current
width is checked against the start cut, the next one by its loads. -/
def slotParams (dt : File) (base : Nat) (move : Bool) : Option Params := do
  let focus := if move then controllerEnd dt base else base
  let rel := focus - Fdt.word dt 8
  let origin := if move then focus-400 else base
  -- The inspector scans the last two bytes of the MMU suffix as
  -- nonzero ASCII. The iterator reuses the same axes for the next
  -- CPU name. No other probe segment reads these suffixes.
  let digits := if move then focus+8 else focus+288
  let p ← parameters dt origin (Fdt.word dt 12 - 4) (Fdt.word dt 36 - rel - cpuRoom)
    (dt.byte digits - 1)
    (dt.byte (digits+1) - 1) (dt.byte (focus+10) - 1)
    ((formAt dt base).length - 5) 0
  return (p.cpu dt focus).previous dt base

def suggest (a : Arm) (dt : File) (c : Cut) : Option (Params × Form) := do
  let returning := a == .resume
  let r : Nat := if returning then 24 else 11
  let some (Value.ptr x) := c.regs[r]? | none
  let base := x.toNat - (if returning then 148 else 72)
  let nextForm := if a == .inspect then .one else formAt dt (controllerEnd dt base)
  return (← slotParams dt base (a != .inspect), nextForm)

private def eqCells : (xs ys : Cells) → Decidable (xs = ys)
  | [],[] => isTrue rfl
  | [],_::_ | _::_,[] => isFalse (by intro h; contradiction)
  | ⟨i,n,x⟩::xs,⟨j,m,y⟩::ys =>
    if h : i = j ∧ n = m ∧ x = y then
      match eqCells xs ys with
      | isTrue e => isTrue (by obtain ⟨rfl,rfl,rfl⟩ := h; rw [e])
      | isFalse e => isFalse (fun k => e (List.cons.inj k).2)
    else isFalse (fun k => h (Cell.mk.inj (List.cons.inj k).1))

def same (c t : Cut) : Bool :=
  c.pc == t.pc && decide (c.regs = t.regs) && @decide _ (eqCells c.cells t.cells)

theorem same_eq {c t : Cut} (ok : same c t = true) : c = t := by
  simp only [same,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  cases c; cases t
  simp_all

def applyAt (a : Arm) (img : Image) (dt : File) (h : Family.Mask) (c : Cut) :
    Option (Nat × Cut) := do
  let u ← suggest a dt c
  let s := a.segment u.2
  if same c (s.initial.cut u.1) &&
      (Probe.accepts s.reads u.1 h (Feature.framed img dt) &&
       s.path.valid u.1 h (Feature.framed img dt)) then
    some (s.count,s.final.cut u.1)
  else none

theorem applyAt_ok {a : Arm} {img : Image} {dt : File} {h : Family.Mask} {c t : Cut} {n : Nat}
    (hit : applyAt a img dt h c = some (n,t)) :
    Family.advance h (Feature.framed img dt) c n = some t := by
  obtain ⟨⟨p,f⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i ok
  obtain ⟨eq,obs⟩ := Bool.and_eq_true_iff.mp ok
  cases hit
  rw [same_eq eq]
  exact Segment.correct (a.checked f) obs

end M0.Runtime.Reloc.Pattern.ISA
