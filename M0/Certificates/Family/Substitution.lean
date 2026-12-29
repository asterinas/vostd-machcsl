import M0.Certificates.Family.Guard

/-! Substitute arbitrary symbolic values for the initial register
variables of a successful guarded run. The interpreter can only copy
an unresolved variable, never use it as an address or a branch guard.
The substitution is simultaneous, including saved values on the stack. -/
namespace M0.Runtime.Reloc.Family.Substitution
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable (σ : Regs)

def value : Value → Value
  | .reg i => σ i
  | .lit x => .lit x
  | .ptr k => .ptr k

def regs (r : Regs) : Regs := fun i => value σ (r i)
def cell (x : Cell) : Cell := {x with value := value σ x.value}
def model (s : Model) : Model := ⟨regs σ s.regs,s.cells.map (cell σ)⟩

/-- External observations may themselves mention register variables.
Such variables must keep their meanings under the proposed substitution. -/
def Fixed (d : Data) : Prop := ∀ a op v, d.extra a op = some v → value σ v = v

variable {a b x : Value} {r t : Regs} {pc npc pf : PAddr}

theorem get (r : Regs) (i : Reg) : (regs σ r).get i = value σ (r.get i) := by
  unfold Regs.get
  split <;> rfl

theorem set (r : Regs) (i : Reg) (v : Value) :
    regs σ (r.set i v) = (regs σ r).set i (value σ v) := by
  funext j
  unfold regs Regs.set
  split <;> rfl

private theorem add (hit : a.add b = some x) :
    (value σ a).add (value σ b) = some (value σ x) := by
  cases a <;> cases b <;> simp [Value.add] at hit
  all_goals first
    | subst x; rfl
    | obtain ⟨rfl,rfl⟩ := hit
      simp only [value]
      rename_i i
      cases σ i <;> simp [Value.add]

private theorem sub (hit : a.sub b = some x) :
    (value σ a).sub (value σ b) = some (value σ x) := by
  cases a <;> cases b <;> cases hit <;> rfl

private theorem band (hit : a.band b = some x) :
    (value σ a).band (value σ b) = some (value σ x) := by
  cases a <;> cases b <;> simp [Value.band] at hit
  all_goals first | subst x; rfl | obtain ⟨e,rfl⟩ := hit; simp [value,Value.band,e]

private theorem test {op : bop} {q : Bool} (hit : Value.test op a b = some q) :
    Value.test op (value σ a) (value σ b) = some q := by
  cases a <;> cases b <;> first | exact hit | contradiction

private theorem unary {f : PAddr → PAddr} (hit : Value.unary f a = some x) :
    Value.unary f (value σ a) = some (value σ x) := by
  cases a <;> cases hit
  rfl

private theorem binary {f : PAddr → PAddr → PAddr} (hit : Value.binary f a b = some x) :
    Value.binary f (value σ a) (value σ b) = some (value σ x) := by
  cases a <;> cases b <;> cases hit
  rfl

private theorem sltu (hit : Value.sltu a b = some x) :
    Value.sltu (value σ a) (value σ b) = some (value σ x) := by
  cases a <;> cases b <;> simp [Value.sltu] at hit
  · subst x; rfl
  all_goals
    obtain ⟨⟨e,k⟩,rfl⟩ := hit
    simp [value,Value.sltu,e,k]

private theorem integer {op : IntegerOp} (hit : r.integer op = some x) :
    (regs σ r).integer op = some (value σ x) := by
  cases op <;> simp only [Regs.integer,get] at hit ⊢ <;> try contradiction
  all_goals first | exact sltu σ hit | exact binary σ hit | exact unary σ hit

private theorem write {i : Reg} {a b : Option Value}
    (hit : Regs.write npc r i a = some (pf,t))
    (copy : ∀ x, a = some x → b = some (value σ x)) :
    Regs.write npc (regs σ r) i b = some (pf,regs σ t) := by
  unfold Regs.write at hit ⊢
  split at hit <;> try contradiction
  rename_i nz
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp hit
  rw [Value.force_eq] at h
  cases h
  rw [ite_eq_left nz,copy _ hv,Option.bind_some,Value.force_eq,set]

private theorem simple {op : Bare.Op} (hit : Regs.simple pc npc r op = some (pf,t)) :
    Regs.simple pc npc (regs σ r) op = some (pf,regs σ t) := by
  cases op <;> simp only [Regs.simple,get] at hit ⊢ <;> try contradiction
  case branch op s t i =>
    split at hit <;> try contradiction
    rename_i good
    obtain ⟨q,a,b⟩ := Option.map_eq_some_iff.mp hit
    cases b
    rw [ite_eq_left good,test σ a]
    rfl
  all_goals
    apply write σ hit
    intro x e
    first
    | cases e; rfl
    | exact add σ e
    | exact sub σ e
    | exact band σ e
    | exact unary σ e

private theorem core {op : Action} (hit : Regs.core pc npc r op = some (pf,t)) :
    Regs.core pc npc (regs σ r) op = some (pf,regs σ t) := by
  cases op <;> simp only [Regs.core,get] at hit ⊢ <;> try contradiction
  case simple => exact simple σ hit
  case fence =>
    split at hit <;> try contradiction
    rename_i ok
    cases hit
    rw [ite_eq_left ok]
  case jalr i j k =>
    obtain ⟨q,a,b⟩ := Option.map_eq_some_iff.mp hit
    have h : (value σ (r.get j)).literal = some q := by
      cases u : r.get j <;> rw [u] at a <;> first | contradiction | exact a
    rw [h,Option.map_some]
    split at b <;> rename_i e <;> cases b
    · rw [ite_eq_left e]
    rw [ite_eq_right e,set]
    rfl
  all_goals
    apply write σ hit
    intro x e
    first | exact band σ e | exact binary σ e

variable {cs cs' : Cells} {j n : Nat}

private theorem lookup (hit : Reloc.lookup j n cs = some x) :
    Reloc.lookup j n (cs.map (cell σ)) = some (value σ x) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    simp only [Reloc.lookup,List.map_cons,cell] at hit ⊢
    split at hit <;> rename_i test
    · cases hit
      rw [ite_eq_left test]
    rw [ite_eq_right test]
    exact ih hit

private theorem narrow (hit : Reloc.narrow j cs = some x) :
    Reloc.narrow j (cs.map (cell σ)) = some (value σ x) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    simp only [Reloc.narrow,List.map_cons,cell] at hit ⊢
    split at hit <;> rename_i test
    · rw [ite_eq_left test]
      exact unary σ hit
    rw [ite_eq_right test]
    exact ih hit

private theorem peek (hit : Reloc.peek j n cs = some x) :
    Reloc.peek j n (cs.map (cell σ)) = some (value σ x) := by
  unfold Reloc.peek at hit ⊢
  split at hit <;> rename_i e
  · rw [ite_eq_left e]
    exact narrow σ hit
  rw [ite_eq_right e]
  exact lookup σ hit

private theorem extend {op : Load} (hit : Reloc.extend op a = some x) :
    Reloc.extend op (value σ a) = some (value σ x) := by
  cases op <;> simp only [Reloc.extend] at hit ⊢
  all_goals first | exact unary σ hit | cases hit; rfl

private theorem store (c : Cell) (cs : Cells) :
    (c.put cs).map (cell σ) = (cell σ c).put (cs.map (cell σ)) := by
  simp only [Cell.put,List.map_cons]
  congr 1
  induction cs with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filter_cons,List.map_cons,List.filter_cons]
    have eq : (cell σ c).disjoint (cell σ d) = c.disjoint d := rfl
    rw [eq]
    split <;> simp only [List.map_cons,ih]

variable [w : Stack.Window] {d : Data}

private theorem fetch {op : Load} (stable : Fixed σ d) (hit : Reloc.fetch d cs op a = some x) :
    value σ a = a ∧ Reloc.fetch d (cs.map (cell σ)) op a = some (value σ x) := by
  cases a with
  | reg => contradiction
  | ptr i =>
    refine ⟨rfl,?_⟩
    rw [Reloc.fetch] at hit ⊢
    split at hit <;> try contradiction
    rename_i ok
    cases hit
    rw [ite_eq_left ok]
    rfl
  | lit i =>
    refine ⟨rfl,?_⟩
    rw [Reloc.fetch] at hit ⊢
    split at hit <;> rename_i legal
    · rw [ite_eq_left legal]
      split at hit <;> rename_i stack
      · rw [ite_eq_left stack]
        obtain ⟨v,read,ext⟩ := Option.bind_eq_some_iff.mp hit
        rw [peek σ read,Option.bind_some]
        exact extend σ ext
      rw [ite_eq_right stack]
      split at hit
      case isFalse => cases hit
      rename_i ro
      cases hit
      rw [ite_eq_left ro]
      rfl
    rw [ite_eq_right legal,stable _ _ _ hit]
    exact hit

private theorem put {op : Store} (hit : Reloc.put d cs op a x = some cs') :
    Reloc.put d (cs.map (cell σ)) op (value σ a) (value σ x) = some (cs'.map (cell σ)) := by
  cases a with
  | reg | ptr => contradiction
  | lit i =>
    rw [Reloc.put] at hit
    split at hit <;> try contradiction
    rename_i good
    cases hit
    rw [value,Reloc.put,ite_eq_left good,store]
    rfl

variable {s v : Model} {h : Mask}

private theorem act {op : Act} (stable : Fixed σ d)
    (hit : Reloc.act d pc npc s op = some (pf,v)) :
    permits h (model σ s) op = permits h s op ∧
    Reloc.act d pc npc (model σ s) op = some (pf,model σ v) := by
  cases op <;> rw [Reloc.act] at hit ⊢
  case core =>
    obtain ⟨⟨_,_⟩,q,e⟩ := Option.map_eq_some_iff.mp hit
    cases e
    exact ⟨rfl,Option.map_eq_some_iff.mpr ⟨_,core σ q,rfl⟩⟩
  case alu =>
    split at hit
    case isTrue => cases hit
    rename_i nz
    obtain ⟨_,q,e⟩ := Option.map_eq_some_iff.mp hit
    cases e
    rw [ite_eq_right nz]
    exact ⟨rfl,Option.map_eq_some_iff.mpr ⟨_,integer σ q,by simp only [model,set]⟩⟩
  case load op rd rs k =>
    split at hit
    case isFalse => cases hit
    rename_i nz
    obtain ⟨addr,atAddr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,read,e⟩ := Option.bind_eq_some_iff.mp hit
    cases e
    obtain ⟨same,read'⟩ := fetch σ stable read
    have addr' : ((regs σ s.regs).get rs).add (.lit (k.signExtend 64)) = some addr := by
      rw [get]
      exact (add σ atAddr).trans (congrArg some same)
    simp only [permits,model,addr',atAddr,ite_eq_left nz,bind,Option.bind,read',set]
    exact ⟨trivial,rfl⟩
  case store op rs rt k =>
    obtain ⟨addr,atAddr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,wr,e⟩ := Option.bind_eq_some_iff.mp hit
    cases e
    have addr' : ((regs σ s.regs).get rs).add (.lit (k.signExtend 64)) =
        some (value σ addr) := by rw [get]; exact add σ atAddr
    refine ⟨rfl,?_⟩
    simp only [model,addr',get σ _ rt,bind,Option.bind,put σ wr]
    rfl
  case jump =>
    dsimp only at hit ⊢
    split at hit
    case isFalse => cases hit
    rename_i even
    rw [ite_eq_left even]
    split at hit <;> rename_i zero <;> cases hit
    · rw [ite_eq_left zero]; exact ⟨rfl,rfl⟩
    rw [ite_eq_right zero]
    exact ⟨rfl,by simp only [model,set,value]⟩

theorem sites {xs : List Site} (stable : Fixed σ d)
    (hit : Family.sites h d pc s xs = some (pf,v)) :
    Family.sites h d pc (model σ s) xs = some (pf,model σ v) := by
  induction xs generalizing pc s with
  | nil => cases hit; rfl
  | cons i xs ih =>
    rw [Family.sites] at hit
    split at hit
    case isFalse => cases hit
    rename_i guard
    obtain ⟨⟨_,_⟩,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨permitted,step⟩ := act σ (h := h) stable one
    rw [Family.sites,permitted,ite_eq_left guard,step,Option.bind_some]
    exact ih rest

theorem step (stable : Fixed σ d) (hit : Family.step h d pc s = some (pf,v)) :
    Family.step h d pc (model σ s) = some (pf,model σ v) := by
  obtain ⟨_,lookup,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,xs,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp only [Family.step,lookup,bind,Option.bind,xs]
  exact sites σ stable rest

theorem run (stable : Fixed σ d) (hit : Family.run h d pc s n = some (pf,v)) :
    Family.run h d pc (model σ s) n = some (pf,model σ v) := by
  induction n generalizing pc s with
  | zero => cases hit; rfl
  | succ n ih =>
    rw [Family.run] at hit
    obtain ⟨⟨_,_⟩,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    rw [Family.run,step σ stable one,Option.bind_some]
    exact ih rest

def cut (c : Cut) : Cut := Cut.freeze c.pc (model σ c.model)

theorem advance {c t : Cut} (stable : Fixed σ d) (hit : Family.advance h d c n = some t) :
    Family.advance h d (cut σ c) n = some (cut σ t) := by
  obtain ⟨⟨pc,u⟩,rr,rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold Family.advance cut
  rw [Cut.thaw,Cut.thaw]
  change (Family.run h d c.pc _ n).map _ = _
  rw [run σ stable rr]
  rfl

end M0.Runtime.Reloc.Family.Substitution
