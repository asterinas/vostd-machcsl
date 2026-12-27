import M0.Runtime.Reloc.Pattern.Memory

/-! Simulation into Family.run, including its per-load mask check. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768


variable [Stack.Window] {book : Footprint} {p : Params} {h : Family.Mask} {d : Data} {writable : Nat → Bool}
  {pc npc pf : PAddr} {s t : State}

theorem act_ok (w : d.writable = writable) (ok : Probe.accepts book p h d = true)
    {op : Act} (hit : act book writable pc npc s op = some (pf,t)) :
    Family.permits h (s.eval p) op = true ∧
      Reloc.act d pc npc (s.eval p) op = some (pf,t.eval p) := by
  cases op <;> rw [act] at hit <;> simp only [Family.permits,Reloc.act,State.eval,Bank.get_eval]
  case core =>
    obtain ⟨⟨_,_⟩,r,e⟩ := Option.map_eq_some_iff.mp hit
    cases e
    rw [Bank.core_ok p r]
    exact ⟨trivial,rfl⟩
  case alu =>
    split at hit <;> try contradiction
    rename_i nz
    obtain ⟨_,r,e⟩ := Option.map_eq_some_iff.mp hit
    cases e
    rw [ite_eq_right nz,Bank.integer_ok p r,Option.map_some,Bank.set_eval]
    exact ⟨trivial,rfl⟩
  case load =>
    split at hit <;> try contradiction
    rename_i nz
    obtain ⟨a,addr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨x,read,e⟩ := Option.bind_eq_some_iff.mp hit
    cases e
    have ha := Arg.add_ok p addr
    rw [Bank.literal] at ha
    obtain ⟨perm,got⟩ := fetch_ok p ok read
    simp only [ite_eq_left nz,ha,bind,Option.bind,got,Bank.set_eval]
    constructor
    · revert perm
      cases a.eval p <;> exact fun z => z
    rfl
  case store =>
    obtain ⟨a,addr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,store,e⟩ := Option.bind_eq_some_iff.mp hit
    cases e
    have ha := Arg.add_ok p addr
    rw [Bank.literal] at ha
    simp only [ha,bind,Option.bind,put_ok p w store]
    exact ⟨trivial,rfl⟩
  case jump =>
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i even
    cases hit
    rw [ite_eq_left even]
    split <;> simp only [true_and,Bank.set_eval,Bank.literal]

theorem sites_ok (w : d.writable = writable) (ok : Probe.accepts book p h d = true)
    {xs : List Site} (hit : sites book writable pc s xs = some (pf,t)) :
    Family.sites h d pc (s.eval p) xs = some (pf,t.eval p) := by
  induction xs generalizing pc s with
  | nil => cases hit; rfl
  | cons i xs ih =>
    rw [sites] at hit
    split at hit <;> try contradiction
    rename_i same
    obtain ⟨⟨_,_⟩,one,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨perm,step⟩ := act_ok w ok one
    rw [Family.sites,ite_eq_left ⟨same,perm⟩,step,Option.bind_some]
    exact ih tail

theorem step_ok (w : d.writable = writable) (ok : Probe.accepts book p h d = true)
    (hit : step book writable pc s = some (pf,t)) :
    Family.step h d pc (s.eval p) = some (pf,t.eval p) := by
  obtain ⟨b,look,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,xs,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp only [Family.step,look,bind,Option.bind,xs]
  exact sites_ok w ok rest

theorem run_ok (w : d.writable = writable) (ok : Probe.accepts book p h d = true)
    {n : Nat} (hit : run book writable pc s n = some (pf,t)) :
    Family.run h d pc (s.eval p) n = some (pf,t.eval p) := by
  induction n generalizing pc s with
  | zero => cases hit; rfl
  | succ n ih =>
    rw [run] at hit
    obtain ⟨⟨_,_⟩,one,tail⟩ := Option.bind_eq_some_iff.mp hit
    rw [Family.run,step_ok w ok one,Option.bind_some]
    exact ih tail

end M0.Runtime.Reloc.Pattern
