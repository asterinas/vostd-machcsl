import M0.Certificates.Family.Queries.SkipFeature.Lookup.Spec

/-! The inner parser may overwrite its cursor and return buffer. The
tree pointer and the one-byte end flag are between them. Retain both
in the symbolic state across any execution with that write mask. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name} {q : Option Nat}

private theorem clearAt.read {i : Nat} (ok : clearAt i cs = true) :
    narrow i cs = some (.lit 0) := by
  induction cs with
  | nil => cases ok
  | cons x xs ih =>
    rw [clearAt] at ok
    rw [narrow]
    split
    · rename_i inside
      rw [ite_eq_left inside] at ok
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      rw [ok.1.1,ok.1.2,ok.2,Nat.sub_self]
      rfl
    exact ih (by rwa [ite_eq_right (by assumption)] at ok)

theorem Saved.flag (h : Saved f cs) :
    fetch d cs .lbu (.lit (f.sp+72)) = some (.lit 0) := by
  rw [fetch,ite_eq_left (show legal _ Load.lbu.width _ = true from h.legalFlag),
    ite_eq_left (show inStack _ Load.lbu.width = true from h.flagStack)]
  change (narrow (offset (f.sp+72)) cs).bind _ = _
  rw [clearAt.read h.clear]
  rfl

private theorem clearAt.put {i : Nat} (ok : clearAt i cs = true) (x : Cell)
    (apart : x.pos+x.width ≤ i ∨ i+1 ≤ x.pos) : clearAt i (x.put cs) = true := by
  rw [Cell.put,clearAt,ite_eq_right (by omega)]
  induction cs with
  | nil => cases ok
  | cons y ys ih =>
    rw [clearAt] at ok
    rw [List.filter_cons]
    split at ok
    · rename_i inside
      have fields := ok
      simp only [Bool.and_eq_true,beq_iff_eq] at fields
      have sep : x.disjoint y = true := by
        simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
        omega
      rw [ite_eq_left sep,clearAt,ite_eq_left inside,ok]
    rename_i outside
    split
    · rw [clearAt,ite_eq_right outside]
      exact ih ok
    exact ih ok

private theorem Saved.put (h : Saved f cs) (ok : f.valid mask) {op : Store} {a v : Value}
    (write : Reloc.put (f.data img dt) cs op a v = some ys) : Saved f ys := by
  cases a with
  | reg | ptr => cases write
  | lit p =>
    rw [Reloc.put] at write
    split at write <;> try contradiction
    rename_i allow
    cases write
    have apart : offset p+op.width ≤ f.top+16 ∨ f.top+80 ≤ offset p := by
      apply Classical.byContradiction
      intro bad
      let i := max (offset p) (f.top+16)
      have hit : i < offset p+op.width := by
        have : 0 < op.width := by cases op <;> decide
        unfold i; omega
      have perm := List.all_eq_true.mp allow.2.2 (i-offset p) (List.mem_range.mpr (by omega))
      rw [Nat.add_sub_of_le (show offset p ≤ i from Nat.le_max_left _ _)] at perm
      change decide (i < f.top+16 ∨ f.top+80 ≤ i ∧ i < f.top+80+32) = true at perm
      have := of_decide_eq_true perm
      unfold i at *
      omega
    obtain ⟨_,_,tree,flag,_⟩ := ok
    refine ⟨h.tree.put _ ?_,h.legalFlag,h.flagStack,clearAt.put h.clear _ ?_⟩
    · simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
      omega
    dsimp only
    omega

private theorem Saved.act (h : Saved f s.cells) (ok : f.valid mask) {op : Act} {npc : PAddr}
    (hit : Reloc.act (f.data img dt) pc npc s op = some (pf,t)) : Saved f t.cells := by
  cases op <;> rw [Reloc.act] at hit
  case core =>
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact h
  case alu =>
    split at hit <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact h
  case load =>
    split at hit <;> try contradiction
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact h
  case store =>
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,write,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact h.put ok write
  case jump =>
    dsimp only at hit
    split at hit <;> try contradiction
    split at hit <;> cases hit <;> exact h

private theorem Saved.sites (h : Saved f s.cells) (ok : f.valid mask) {xs : List Early.Site}
    (hit : Family.sites mask (f.data img dt) pc s xs = some (pf,t)) : Saved f t.cells := by
  induction xs generalizing pc s with
  | nil => cases hit; exact h
  | cons x xs ih =>
    rw [Family.sites] at hit
    split at hit <;> try contradiction
    obtain ⟨⟨_,_⟩,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact ih (h.act ok one) rest

theorem Saved.run (h : Saved f s.cells) (ok : f.valid mask)
    (hit : Family.run mask (f.data img dt) pc s n = some (pf,t)) : Saved f t.cells := by
  induction n generalizing pc s with
  | zero => cases hit; exact h
  | succ n ih =>
    rw [Family.run] at hit
    obtain ⟨⟨_,_⟩,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
    exact ih (h.sites ok one) rest

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
