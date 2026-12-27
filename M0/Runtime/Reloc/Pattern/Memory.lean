import M0.Runtime.Reloc.Pattern.Run

/-! The projected stack and every accepted observation give the same
load or store as in Reloc. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768


variable (p : Params) {j n : Nat} {cs : Facts} {x a : Arg}

theorem lookup_ok (h : lookup j n cs = some x) :
    Reloc.lookup j n (cs.map (Fact.eval p)) = some (x.eval p) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    simp only [lookup] at h
    simp only [List.map_cons,Reloc.lookup,Fact.eval]
    split at h <;> rename_i e
    · cases h
      rw [ite_eq_left e]
    rw [ite_eq_right e]
    exact ih h

theorem narrow_ok (h : narrow j cs = some x) :
    Reloc.narrow j (cs.map (Fact.eval p)) = some (x.eval p) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [narrow] at h
    simp only [List.map_cons,Reloc.narrow,Fact.eval]
    split at h <;> rename_i e
    · rw [ite_eq_left e]
      exact Arg.unary_ok p _ h
    rw [ite_eq_right e]
    exact ih h

theorem peek_ok (h : peek j n cs = some x) :
    Reloc.peek j n (cs.map (Fact.eval p)) = some (x.eval p) := by
  unfold peek at h
  unfold Reloc.peek
  split at h <;> rename_i e
  · rw [ite_eq_left e]
    exact narrow_ok p h
  rw [ite_eq_right e]
  exact lookup_ok p h

theorem extend_ok {op : Load} (h : extend op a = some x) :
    Reloc.extend op (a.eval p) = some (x.eval p) := by
  cases op <;> simp only [extend] at h <;> simp only [Reloc.extend]
  all_goals first | exact Arg.unary_ok p _ h | cases h; rfl

theorem fetch_ok [Stack.Window] {book : Footprint} {op : Load} {h : Family.Mask} {d : Data}
    (ok : Probe.accepts book p h d = true) (hit : fetch book cs op a = some x) :
    Probe.allowed h op (a.eval p) = true ∧
      Reloc.fetch d (cs.map (Fact.eval p)) op (a.eval p) = some (x.eval p) := by
  unfold fetch at hit
  split at hit
  · rename_i va e
    split at hit
    · rename_i cond
      obtain ⟨leg,stk⟩ := Bool.and_eq_true_iff.mp cond
      obtain ⟨_,r,w⟩ := Option.bind_eq_some_iff.mp hit
      rw [Arg.fixed_ok p e,Reloc.fetch,ite_eq_left leg,ite_eq_left stk,peek_ok p r,Option.bind_some]
      exact ⟨rfl,extend_ok p w⟩
    exact Probe.find_ok ok hit _
  exact Probe.find_ok ok hit _

theorem put_eval (c : Fact) (cs : Facts) :
    (c.put cs).map (Fact.eval p) = (c.eval p).put (cs.map (Fact.eval p)) := by
  simp only [Fact.put,Cell.put,List.map_cons,List.filter_map]
  rfl

theorem put_ok [Stack.Window] {op : Store} {writable : Nat → Bool} {v : Arg} {cs' : Facts}
    {d : Data} (w : d.writable = writable)
    (hit : put writable cs op a v = some cs') :
    Reloc.put d (cs.map (Fact.eval p)) op (a.eval p) (v.eval p) =
      some (cs'.map (Fact.eval p)) := by
  unfold put at hit
  split at hit <;> try contradiction
  rename_i va e
  split at hit <;> try contradiction
  rename_i yes
  cases hit
  rw [Arg.fixed_ok p e,Reloc.put,w,ite_eq_left yes,put_eval]
  rfl

end M0.Runtime.Reloc.Pattern
