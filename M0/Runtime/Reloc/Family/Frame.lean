import M0.Runtime.Reloc.Family.Guard

/-! Extend a successful guarded execution with arbitrary caller stack facts.
A store may destroy a fact even if it only overlaps part of that fact.
Track the actual surviving suffix while executing the proof. Only return
a concrete suffix if every possible survivor is accounted for. -/
namespace M0.Runtime.Reloc.Family.Frame
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [Stack.Window] {d : Data} {u : Nat → Bool} {ys cs cs' : Cells}
  {x a : Value} {h : Mask} {pc npc pf : PAddr} {s t : Model}

omit [Stack.Window] in
private theorem peek_append {i n : Nat} (ok : peek i n cs = some x) :
    peek i n (cs ++ ys) = some x := by
  unfold peek at *
  split
  · rename_i one
    rw [ite_eq_left one] at ok
    induction cs with
    | nil => contradiction
    | cons c cs ih =>
      rw [List.cons_append,narrow]
      rw [narrow] at ok
      split <;> rename_i hit
      · rwa [ite_eq_left hit] at ok
      exact ih ((ite_eq_right hit).symm.trans ok)
  rename_i ne
  rw [ite_eq_right ne] at ok
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.cons_append,lookup]
    rw [lookup] at ok
    split <;> rename_i hit
    · rwa [ite_eq_left hit] at ok
    exact ih ((ite_eq_right hit).symm.trans ok)

private theorem fetch_append {op : Load}
    (ok : fetch {d with writable := u} cs op a = some x) :
    fetch d (cs ++ ys) op a = some x := by
  cases a
  case reg => contradiction
  case ptr => exact ok
  rw [fetch] at ok ⊢
  split at ok <;> rename_i l
  · rw [ite_eq_left l]
    split at ok <;> rename_i st
    · obtain ⟨b,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
      rw [ite_eq_left st,peek_append hit,Option.bind_some]
      exact eq
    rw [ite_eq_right st]
    exact ok
  rw [ite_eq_right l]
  exact ok

def outside (u : Nat → Bool) (y : Cell) : Bool :=
  decide (0 < y.width) && (List.range y.width).all fun j => !u (y.pos+j)

def separate (cs : Cells) (y : Cell) : Bool := cs.all (fun c => c.disjoint y)

/-- Every untouched fact remains. Every remaining fact is disjoint
from all cells currently tracked by the small execution. -/
private def Live (u : Nat → Bool) (ys cs : Cells) (k : Cell → Bool) : Prop :=
  ∀ y ∈ ys, (outside u y = true → k y = true) ∧ (k y = true → separate cs y = true)

private def add (s : Model) (xs : Cells) : Model := {s with cells := s.cells ++ xs}

def Allows (d : Data) (u : Nat → Bool) := ∀ j, u j = true → d.writable j = true

variable {k : Cell → Bool}

private theorem put_append {op : Store} (sub : Allows d u) (live : Live u ys cs k)
    (ok : put {d with writable := u} cs op a x = some cs') :
    ∃ k', put d (cs ++ ys.filter k) op a x = some (cs' ++ ys.filter k') ∧ Live u ys cs' k' := by
  cases a with
  | reg | ptr => contradiction
  | lit va =>
    rw [put] at ok ⊢
    split at ok <;> try contradiction
    rename_i guard
    obtain ⟨legal,stack,permit⟩ := guard
    have perm : (List.range op.width).all (fun j => d.writable (offset va+j)) = true :=
      List.all_eq_true.mpr (fun j hj => sub _ (List.all_eq_true.mp permit j hj))
    cases ok
    let c := Cell.mk (offset va) op.width x
    refine ⟨fun y => k y && c.disjoint y,?_,?_⟩
    · rw [ite_eq_left ⟨legal,stack,perm⟩]
      simp only [Cell.put,List.filter_append,List.filter_filter,List.cons_append,c,Bool.and_comm]
    intro y mem
    obtain ⟨keep,sep⟩ := live y mem
    constructor
    · intro away
      refine Bool.and_eq_true_iff.mpr ⟨keep away,?_⟩
      simp only [Cell.disjoint,c,Bool.or_eq_true,decide_eq_true_eq]
      apply Classical.byContradiction
      intro overlap
      obtain ⟨pos,away'⟩ := Bool.and_eq_true_iff.mp away
      have ypos := of_decide_eq_true pos
      have opos : 0 < op.width := by cases op <;> decide
      let i := max (offset va) y.pos
      have off : offset va ≤ i := Nat.le_max_left _ _
      have start : y.pos ≤ i := Nat.le_max_right _ _
      have endp : i = offset va ∨ i = y.pos := by unfold i; rw [Nat.max_def]; split <;> simp
      have hu : u (offset va + (i-offset va)) = true :=
        List.all_eq_true.mp permit _ (List.mem_range.mpr (by omega))
      have hu' : (!u (y.pos + (i-y.pos))) = true :=
        List.all_eq_true.mp away' _ (List.mem_range.mpr (by omega))
      rw [Nat.add_sub_of_le off] at hu
      rw [Nat.add_sub_of_le start,hu] at hu'
      cases hu'
    intro kept
    obtain ⟨old,new⟩ := Bool.and_eq_true_iff.mp kept
    refine List.all_eq_true.mpr ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl|rest
    · exact new
    exact List.all_eq_true.mp (sep old) _ (List.mem_filter.mp rest).1

private theorem act_append {op : Act} (sub : Allows d u) (live : Live u ys s.cells k)
    (hit : act {d with writable := u} pc npc s op = some (pf,t)) :
    ∃ k', act d pc npc (add s (ys.filter k)) op = some (pf,add t (ys.filter k')) ∧
      Live u ys t.cells k' := by
  cases op <;> rw [act] at hit ⊢
  case core =>
    obtain ⟨⟨_,_⟩,r,e⟩ := Option.map_eq_some_iff.mp hit
    cases e
    exact ⟨k,Option.map_eq_some_iff.mpr ⟨_,r,rfl⟩,live⟩
  case alu =>
    split at hit <;> try contradiction
    rename_i nz
    obtain ⟨_,r,e⟩ := Option.map_eq_some_iff.mp hit
    cases e
    rw [ite_eq_right nz]
    exact ⟨k,Option.map_eq_some_iff.mpr ⟨_,r,rfl⟩,live⟩
  case load =>
    split at hit <;> try contradiction
    rename_i nz
    obtain ⟨_,addr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,read,e⟩ := Option.bind_eq_some_iff.mp hit
    cases e
    rw [ite_eq_left nz]
    refine ⟨k,?_,live⟩
    simp only [add,addr,bind,Option.bind,fetch_append read]
    rfl
  case store =>
    obtain ⟨_,addr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,store,e⟩ := Option.bind_eq_some_iff.mp hit
    cases e
    obtain ⟨k',ok,live'⟩ := put_append sub live store
    refine ⟨k',?_,live'⟩
    simp only [add,addr,bind,Option.bind,ok]
    rfl
  case jump =>
    dsimp only at hit ⊢
    split at hit <;> try contradiction
    rename_i even
    rw [ite_eq_left even]
    split <;> rename_i z
    · rw [ite_eq_left z] at hit
      cases hit
      exact ⟨k,rfl,live⟩
    rw [ite_eq_right z] at hit
    cases hit
    exact ⟨k,rfl,live⟩

private theorem sites_append {xs : List Site} (sub : Allows d u) (live : Live u ys s.cells k)
    (hit : sites h {d with writable := u} pc s xs = some (pf,t)) :
    ∃ k', sites h d pc (add s (ys.filter k)) xs = some (pf,add t (ys.filter k')) ∧
      Live u ys t.cells k' := by
  induction xs generalizing pc s k with
  | nil => cases hit; exact ⟨k,rfl,live⟩
  | cons i xs ih =>
    rw [sites] at hit
    split at hit <;> try contradiction
    rename_i guard
    obtain ⟨⟨_,_⟩,one,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,step,live'⟩ := act_append sub live one
    have eq : permits h (add s (ys.filter k)) i.act = permits h s i.act := by
      cases i.act <;> rfl
    rw [sites,eq,ite_eq_left guard,step,Option.bind_some]
    exact ih live' tail

private theorem step_append (sub : Allows d u) (live : Live u ys s.cells k)
    (hit : step h {d with writable := u} pc s = some (pf,t)) :
    ∃ k', step h d pc (add s (ys.filter k)) = some (pf,add t (ys.filter k')) ∧
      Live u ys t.cells k' := by
  obtain ⟨b,look,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,xs,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp only [step,look,bind,Option.bind,xs]
  exact sites_append sub live rest

private theorem run_append {n : Nat} (sub : Allows d u) (live : Live u ys s.cells k)
    (hit : run h {d with writable := u} pc s n = some (pf,t)) :
    ∃ k', run h d pc (add s (ys.filter k)) n = some (pf,add t (ys.filter k')) ∧
      Live u ys t.cells k' := by
  induction n generalizing pc s k with
  | zero => cases hit; exact ⟨k,rfl,live⟩
  | succ n ih =>
    rw [run] at hit
    obtain ⟨⟨_,_⟩,one,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,step,live'⟩ := step_append sub live one
    rw [run,step,Option.bind_some]
    exact ih live' tail

/-- Every old cell must either lie outside the write set or clash
with a final cell. Reject ambiguous partial overwrites. -/
def covers (u : Nat → Bool) (before after ys : Cells) : Bool :=
  ys.all fun y => separate before y && (outside u y || !separate after y)

theorem extend {n : Nat} (sub : Allows d u) (ok : covers u s.cells t.cells ys = true)
    (hit : run h {d with writable := u} pc s n = some (pf,t)) :
    run h d pc {s with cells := s.cells ++ ys} n =
      some (pf,{t with cells := t.cells ++ ys.filter (outside u)}) := by
  have check := fun y mem => Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok y mem)
  have live : Live u ys s.cells (fun _ => true) :=
    fun y mem => ⟨fun _ => rfl,fun _ => (check y mem).1⟩
  obtain ⟨k,exec,last⟩ := run_append sub live hit
  have eq : ys.filter k = ys.filter (outside u) := by
    apply List.filter_congr
    intro y mem
    obtain ⟨keep,sep⟩ := last y mem
    cases free : outside u y
    · have test := (check y mem).2
      cases hk : k y
      · rfl
      rw [free,sep hk] at test
      contradiction
    exact keep free
  rw [eq,List.filter_eq_self.mpr (fun _ _ => rfl)] at exec
  exact exec

end M0.Runtime.Reloc.Family.Frame
