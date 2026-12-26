import M0.Runtime.Geometry.Restore

/-! Frame a word through a straight-line site schedule by checking
the store addresses only. Loads may cross the protected word, so an
FDT header can be read without losing its enclosing byte range. -/

namespace M0.Runtime.Geometry.Scope
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.View

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def permits (d : Interval) (r : RegMap) (op : Act) : Bool :=
  match op with
  | .store op rs _ k =>
    let a := physical (effective r rs k)
    decide (d.start ≤ a.toNat ∧ a.toNat + op.width ≤ d.start + d.len)
  | _ => true

def checked (d : Interval) (s : State) : List Site → Bool
  | [] => true
  | i :: rest => permits d s.regs i.act &&
      match i.act.run i.pc (i.row.npc i.pc) s with
      | some (_,t) => checked d t rest
      | none => false

variable {d : Interval} {s t u w : State} {a : PAddr} {k : Nat} {x : BitVec (8*k)}
  {bank : RamBank} {pc pf : PAddr} {xs : List Site}

private theorem step {i : Site} (h : permits d s.regs i.act = true)
    (run : i.act.run i.pc (i.row.npc i.pc) s bank = some (pf,t))
    (word : Report.Word s.mem a k x) (sep : d.apart ⟨a.toNat,k⟩) :
    Report.Word t.mem a k x := by
  by_cases test : Return.noStore i.act = true
  · have one : Early.run i.pc s [i] bank = some (pf,t) := by
      rw [Early.run,ite_eq_left rfl,run]; rfl
    rw [Return.readOnly (by simp [test]) one]
    exact word
  cases hi : i.act with
  | store op rs rt off =>
    rw [hi,permits] at h
    have bounds := of_decide_eq_true h
    unfold effective at bounds
    simp only [hi,Act.run,Store.run,withWord_eq,applyWord_eq] at run
    split at run
    case isFalse => contradiction
    obtain ⟨_,inner,eq⟩ := Option.map_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,wr,hw⟩ := Option.map_eq_some_iff.mp inner
    cases hw
    cases eq
    apply View.keep wr word
    simp only [Interval.apart] at sep
    unfold apart
    omega
  | _ => rw [hi] at test; exact False.elim (test rfl)

theorem keep (ok : checked d s xs = true) (rel : simulation.holds s t)
    (src : Early.run pc s xs = some (pf,u))
    (dest : Early.run pc t xs bank = some (pf,w)) (cover : View.backed bank s.mem)
    (word : Report.Word t.mem a k x) (sep : d.apart ⟨a.toNat,k⟩) :
    Report.Word w.mem a k x := by
  induction xs generalizing pc s t with
  | nil => cases dest; exact word
  | cons i xs ih =>
    rw [Early.run] at src dest
    split at src
    case isFalse => contradiction
    rename_i guard
    rw [ite_eq_left guard] at dest
    obtain ⟨⟨nextPC,nextS⟩,act,tail⟩ := Option.bind_eq_some_iff.mp src
    rw [checked,Bool.and_eq_true,act] at ok
    obtain ⟨legal,inside⟩ := View.act_bank cover act
    obtain ⟨v,large,q⟩ := simulation.act bank _ _ _ rel legal
    dsimp only at large
    rw [large,Option.bind_some] at dest
    have permit := ok.1
    rw [rel.1] at permit
    exact ih ok.2 q tail dest inside (step permit large word sep)

end M0.Runtime.Geometry.Scope
