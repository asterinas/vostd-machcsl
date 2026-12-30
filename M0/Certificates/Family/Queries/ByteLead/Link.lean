import M0.Certificates.Family.Queries.ByteLead.Proof
import M0.Certificates.Family.Queries.ByteScan.Link

/-! Infer the current index and alignment delta from the caller's
registers without an assumption on the shape of the containing node. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteLead
open MachCSL ByteScan

def inferCursor (r : Regs) : Option (Slice × Nat) := do
  let (src,a) ← Storage.parse (r.get 11)
  let n ← (r.get 12).literal
  let i ← (r.get 13).literal
  let delta ← (r.get 14).literal
  return (⟨src,a.toNat,n.toNat,delta⟩,i.toNat)

private def Slice.ready (p : Slice) (pc : PAddr) (r : Regs) (i : Nat) : Prop :=
  pc = Ascii.leadPC ∧ r 11 = p.src.address (Ascii.idx p.addr) ∧ r 12 = .lit (Ascii.idx p.size) ∧
  r 14 = .lit p.delta ∧ r 13 = .lit (Ascii.idx i)

private instance (p : Slice) (pc : PAddr) (r : Regs) (i : Nat) : Decidable (p.ready pc r i) := by
  unfold Slice.ready
  infer_instance

variable [Stack.Window]

def apply (h : Mask) (d : Data) (pc : PAddr) (s : Model) (p : Slice) (i : Nat) : Option (Nat × Cut) :=
  if decide (p.ready pc s.regs i ∧ i < p.size ∧ p.size < 2^64 ∧ d.size < 2^64 ∧
      p.addr + p.size ≤ p.src.limit d) && p.src.contains (p.addr + i) (p.size - i) then
    let ans := search d p i (p.size - i)
    if p.src.check h (p.addr + i) (ans.last - i+1) then
      some (ans.blocks,Cut.freeze ans.pc (ans.finish p s))
    else none
  else none

theorem sound {h : Mask} {d : Data} {pc : PAddr} {s : Model} {p : Slice} {i n : Nat} {q : Cut}
    (ok : apply h d pc s p i = some (n,q)) :
    Family.advance h d (Cut.freeze pc s) n = some q := by
  dsimp only [apply] at ok
  split at ok <;> try contradiction
  rename_i start
  obtain ⟨⟨rfl,addr,size,delta,index⟩,room,width,small,limit⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp start).1
  split at ok <;> try contradiction
  rename_i clear
  have path := run (h := h) p s i (s.regs 18) (n := p.size - i)
    (by omega) (by omega) width small limit (fun k lo hi => Storage.permits clear k lo (by omega))
  have same : p.frame s i (s.regs 18) = s := by
    rw [Slice.frame,preserve addr,preserve size,preserve delta,preserve index,
      preserve (r := s.regs) (i := 18) rfl]
  dsimp only at path
  rw [same] at path
  cases ok
  rw [Family.advance,Cut.thaw]
  exact congrArg (Option.map fun x => Cut.freeze x.1 x.2) path

def rule (h : Mask) (d : Data) : Segments.Rule h d where
  apply pc s := (inferCursor s.regs).bind fun (p,i) => apply h d pc s p i
  sound := by
    intro pc s n q ok
    obtain ⟨⟨p,i⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact sound ok

end M0.Runtime.Reloc.Family.Queries.ByteLead
