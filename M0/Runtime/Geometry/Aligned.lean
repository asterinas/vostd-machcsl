import M0.Runtime.Geometry.Route

/-! Normalize accesses across an aligned boundary inside a stack
frame. A small source span may cover several destination spans. Only
aligned 1, 2, 4 and 8 byte accesses must be realizable, because these
are the widths checked by Early.Act. Arbitrary unaligned or wider
requests need not lift. -/

namespace M0.Runtime.Geometry.Aligned
open MachCSL LeanRV64D M0.Early M0.Mapped View

set_option maxHeartbeats 1600000

def Legal (p : Interval) := p.len ∈ [1,2,4,8] ∧ p.start % p.len = 0
instance (p : Interval) : Decidable (Legal p) := by unfold Legal; infer_instance

def Covered (m t : Memory) := ∀ p, Legal p → View.available m p → View.available t p

def Rel (m t : Memory) :=
  View.separated m ∧ View.separated t ∧ Covered m t ∧ ∃ f, fits m f ∧ fits t f

variable {m t m' : Memory} {a : PAddr} {n : Nat} {v : Option (BitVec (8*n))} {w : BitVec (8*n)}

theorem access (r : Rel m t) (ok : Legal ⟨a.toNat,n⟩)
    (h : Early.access a n v m = some (w,m')) :
    ∃ t', Early.access a n v t = some (w,t') ∧ Rel m' t' := by
  obtain ⟨sm,st,inc,f,fm,ft⟩ := r
  have hm := required h
  obtain ⟨_,hm',dom,real⟩ := realize sm fm hm v
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hm'))
  obtain ⟨t',ht',dom',real'⟩ := realize st ft (inc _ ok hm) v
  refine ⟨t',ht',?_,?_,?_,_,real,real'⟩
  · unfold View.separated; rwa [dom]
  · unfold View.separated; rwa [dom']
  · unfold Covered View.available; rw [dom,dom']; exact inc

theorem word (r : Rel m t) (ok : Legal ⟨a.toNat,n⟩)
    (h : Report.Word m a n w) : Report.Word t a n w := by
  obtain ⟨u,out,rel⟩ := access r ok (show Early.access a n none m = some (w,m) from h)
  have e : u = t := by
    clear r h rel
    induction t generalizing u with
    | nil => contradiction
    | cons s rest ih =>
      rw [Early.access] at out
      split at out
      · cases out; rfl
      obtain ⟨⟨_,_⟩,q,eq⟩ := Option.map_eq_some_iff.mp out
      cases eq
      exact congrArg _ (ih _ q)
  subst u
  exact out

private theorem keep {t' : Memory} (h : Early.access a n v m = some (w,m'))
    (q : Early.access a n v t = some (w,t')) : Frame m t t' := by
  intro b k y free old
  exact View.keep q old (outside_access h free)

private theorem preserve (m t : Memory) : Frame m t t := fun _ h => h

variable {s u : State} {pc npc pf : PAddr} {bank : RamBank}

private theorem step {op : Act} (r : Rel s.mem t)
    (exec : op.run pc npc s bank = some (pf,u)) :
    ∃ v : Memory, op.run pc npc ⟨s.regs,t⟩ bank = some (pf,⟨u.regs,v⟩) ∧
      Rel u.mem v ∧ Frame s.mem t v ∧ u.mem.map area = s.mem.map area ∧ v.map area = t.map area := by
  cases op with
  | core op =>
    simp only [Act.run] at exec ⊢
    obtain ⟨⟨dest,result⟩, ok, eq⟩ := Option.map_eq_some_iff.mp exec
    cases eq
    rw [ok]
    exact ⟨_,rfl,r,preserve _ _,rfl,rfl⟩
  | alu d op =>
    simp only [Act.run] at exec ⊢
    split at exec
    · contradiction
    rename_i hd
    rw [ite_eq_right hd]
    cases exec
    exact ⟨_,rfl,r,preserve _ _,rfl,rfl⟩
  | jump d imm =>
    simp only [Act.run] at exec ⊢
    split at exec
    · rename_i ha
      rw [ite_eq_left ha]
      by_cases hz : d = 0#5 <;> simp only [hz,ite_true,ite_false] at exec ⊢ <;>
        cases exec <;> exact ⟨_,rfl,r,preserve _ _,rfl,rfl⟩
    contradiction
  | load op d rs k =>
    simp only [Act.run,Load.run,withWord_eq,applyWord_eq] at exec ⊢
    split at exec
    case isFalse => contradiction
    rename_i yes
    obtain ⟨_,inner,eq⟩ := Option.map_eq_some_iff.mp exec
    cases eq
    obtain ⟨⟨_,_⟩,rd,he⟩ := Option.map_eq_some_iff.mp inner
    cases he
    have hl := yes
    simp only [legal,Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
    obtain ⟨v,out,rel⟩ := access (n := op.width) r ⟨by change op.width ∈ [1,2,4,8]; cases op <;> decide,hl.2.1.2⟩ rd
    rw [ite_eq_left yes,out]
    exact ⟨v,rfl,rel,keep rd out,shape rd,shape out⟩
  | store op rs rt k =>
    simp only [Act.run,Store.run,withWord_eq,applyWord_eq] at exec ⊢
    split at exec
    case isFalse => contradiction
    rename_i yes
    obtain ⟨_,inner,eq⟩ := Option.map_eq_some_iff.mp exec
    cases eq
    obtain ⟨⟨_,_⟩,wr,he⟩ := Option.map_eq_some_iff.mp inner
    cases he
    have hl := yes
    simp only [legal,Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
    obtain ⟨v,out,rel⟩ := access (n := op.width) r ⟨by change op.width ∈ [1,2,4,8]; cases op <;> decide,hl.1.2⟩ wr
    rw [ite_eq_left yes,out]
    exact ⟨v,rfl,rel,keep wr out,shape wr,shape out⟩

theorem run {ops : List Site} (r : Rel s.mem t)
    (exec : Early.run pc s ops bank = some (pf,u)) :
    ∃ v : Memory, Early.run pc ⟨s.regs,t⟩ ops bank = some (pf,⟨u.regs,v⟩) ∧
      Rel u.mem v ∧ Frame s.mem t v ∧ u.mem.map area = s.mem.map area ∧ v.map area = t.map area := by
  induction ops generalizing s pc t with
  | nil =>
    cases exec
    exact ⟨_,rfl,r,preserve _ _,rfl,rfl⟩
  | cons x xs ih =>
    rw [Early.run] at exec ⊢
    split at exec
    case isFalse => contradiction
    rename_i ok
    obtain ⟨⟨q,y⟩,hop,tail⟩ := Option.bind_eq_some_iff.mp exec
    obtain ⟨w,hv,rel,fr,dom,dst⟩ := step r hop
    obtain ⟨v,out,rel',fr',dom',dst'⟩ := ih rel tail
    rw [ite_eq_left ok,hv,Option.bind_some]
    refine ⟨v,out,rel',?_,dom'.trans dom,dst'.trans dst⟩
    intro b k x free old
    refine fr' ?_ (fr free old)
    unfold View.outside
    rw [dom]
    exact free

end M0.Runtime.Geometry.Aligned
