import M0.Runtime.Reloc.Family.Checks
import M0.Runtime.Allocation.Memory

/-! Transfer guarded traces to the ordinary symbolic interpreter.
Only the guarded source execution has to be evaluated. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Compatible (h : Hole) (d e : Data) : Prop where
  size : e.size = d.size
  ro : e.ro = d.ro
  writable : e.writable = d.writable
  extra : e.extra = d.extra
  text : ∀ j < d.size, h.outside j 1 → e.text j = d.text j

variable [Stack.Window] {h : Hole} {d e : Data} {pc pf : PAddr} {s t : Model}

namespace Compatible

theorem fetch_ptr (a : Compatible h d e) (cs : Cells) (op : Load) (k : PAddr)
    (ok : h.outside k.toNat op.width) :
    fetch e cs op (.ptr k) = fetch d cs op (.ptr k) := by
  have eq : readable e k op.width = readable d k op.width := by rw [readable,readable,a.size]
  rw [fetch,fetch,eq]
  split
  · rename_i bound
    simp only [readable,Bool.and_eq_true,decide_eq_true_eq] at bound
    rw [Allocation.read_ext e.text d.text k.toNat op.width (by
      intro j hj
      exact a.text _ (by omega) (by unfold Hole.outside at *; omega))]
  · rfl

theorem act_eq (a : Compatible h d e) (pc npc : PAddr) {op : Act}
    (ok : permits h s op = true) : act e pc npc s op = act d pc npc s op := by
  cases op with
  | load op rd rs k =>
    cases addr : (s.regs.get rs).add (.lit (k.signExtend 64)) with
    | none => simp only [act,addr,bind,Option.bind]
    | some v =>
      cases v with
      | ptr j =>
        simp only [permits,addr,decide_eq_true_eq] at ok
        simp only [act,addr,bind,Option.bind,a.fetch_ptr s.cells op j ok]
      | lit j => simp only [act,addr,bind,Option.bind,fetch,a.ro,a.extra]
      | reg j => simp only [act,addr,bind,Option.bind,fetch]
  | store => simp only [act,put,a.writable]
  | _ => rfl

theorem sites_ok (a : Compatible h d e) {xs : List Site}
    (r : sites h d pc s xs = some (pf,t)) : Reloc.sites e pc s xs = some (pf,t) := by
  induction xs generalizing pc s with
  | nil => exact r
  | cons i xs ih =>
    rw [sites] at r
    split at r
    case isFalse => cases r
    rename_i ok
    obtain ⟨⟨q,u⟩,head,tail⟩ := Option.bind_eq_some_iff.mp r
    rw [Reloc.sites,ite_eq_left ok.1,a.act_eq _ _ ok.2,head,Option.bind_some]
    exact ih tail

theorem step_ok (a : Compatible h d e)
    (r : step h d pc s = some (pf,t)) : Reloc.step program e pc s = some (pf,t) := by
  obtain ⟨b,look,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨xs,hx,r⟩ := Option.bind_eq_some_iff.mp r
  exact Option.bind_eq_some_iff.mpr ⟨b,look,Option.bind_eq_some_iff.mpr ⟨xs,hx,a.sites_ok r⟩⟩

theorem run_ok (a : Compatible h d e) {n : Nat}
    (r : run h d pc s n = some (pf,t)) : Reloc.run program e pc s n = some (pf,t) := by
  induction n generalizing pc s with
  | zero => exact r
  | succ n ih =>
    rw [run] at r
    obtain ⟨⟨q,u⟩,head,tail⟩ := Option.bind_eq_some_iff.mp r
    rw [Reloc.run,a.step_ok head,Option.bind_some]
    exact ih tail

theorem advance_ok (a : Compatible h d e) {c q : Cut} {n : Nat}
    (r : advance h d c n = some q) : Cut.advance e c n = some q := by
  obtain ⟨⟨pc,s⟩,exec,rfl⟩ := Option.map_eq_some_iff.mp r
  rw [Cut.advance,a.run_ok exec,Option.map_some]

theorem assemble (a : Compatible h d e) {post : Cut → Prop} {c : Cut} {n : Nat}
    (r : Trace h d post c n) : ∃ q, Cut.advance e c n = some q ∧ post q := by
  obtain ⟨xs,rfl,r⟩ := r
  induction xs generalizing c with
  | nil => exact ⟨c,a.advance_ok r.1,r.2⟩
  | cons x xs ih =>
    obtain ⟨left,right⟩ := r
    obtain ⟨t,k,last⟩ := ih right
    simp only [List.map_cons,List.sum_cons]
    exact ⟨t,Cut.combine (a.advance_ok left) k,last⟩

end Compatible
end M0.Runtime.Reloc.Family
