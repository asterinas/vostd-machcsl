import M0.Certificates.Family.Queries.FindNext.Extension

/-! Restrict checked traces to a shorter stack window with the same base.
A successful stack load needs a known cell. Every new cell must have
passed the writable-byte check. Together these facts bound all accesses,
including narrow loads from the interior of an existing word. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open private M0.Runtime.Reloc.Family.Queries.FindNext.narrowMember
  from M0.Certificates.Family.Queries.FindNext.Sparse

structure WindowCut (src dst : Stack.Window) (d : Data) : Prop where
  depth : dst.depth = src.depth
  size : dst.size ≤ src.size
  allow : ∀ j, d.writable j = true → j < dst.size

variable {src dst : Stack.Window} {mask : Mask} {d : Data}
  {s t : Model} {xs ys : Cells} {pc pf npc a : PAddr}
  {j n : Nat} {x y : Value} {c q : Cut}

namespace WindowCut

def Low (dst : Stack.Window) (xs : Cells) := ∀ x ∈ xs, x.pos + x.width ≤ dst.size

private theorem peek_bound (low : Low dst xs) (read : peek j n xs = some x) : j+n ≤ dst.size := by
  unfold peek at read
  split at read
  · obtain ⟨c,mem,idx,_⟩ := M0.Runtime.Reloc.Family.Queries.FindNext.narrowMember read
    have := low c mem
    omega
  exact low _ (member read)

private theorem base (h : WindowCut src dst d) : @Stack.base dst = @Stack.base src := by
  unfold Stack.base
  rw [h.depth]

private theorem legal (h : WindowCut src dst d) : @Stack.localBank dst = @Stack.localBank src := by
  unfold Stack.localBank
  rw [h.base]

private theorem off (h : WindowCut src dst d) : @offset dst a = @offset src a := by
  unfold offset
  rw [h.base]

private theorem within (h : WindowCut src dst d) (inside : @inStack src a n = true)
    (bound : @offset src a + n ≤ dst.size) : @inStack dst a n = true := by
  unfold inStack
  rw [h.base]
  simp only [inStack,Span.covers,Bool.and_eq_true,decide_eq_true_eq] at inside ⊢
  unfold offset at bound
  exact ⟨inside.1,by change _ ≤ _ + dst.size; omega⟩

private theorem outside (h : WindowCut src dst d) (miss : ¬ @inStack src a n = true) :
    ¬ @inStack dst a n = true := by
  unfold inStack
  rw [h.base]
  simp only [inStack,Span.covers,Stack.size,Bool.and_eq_true,decide_eq_true_eq] at miss ⊢
  have := h.size
  omega

private theorem fetch {op : Load} (h : WindowCut src dst d) (low : Low dst xs)
    (hit : @Reloc.fetch src d xs op x = some y) : @Reloc.fetch dst d xs op x = some y := by
  cases x with
  | reg | ptr => exact hit
  | lit a =>
    simp only [Reloc.fetch] at hit ⊢
    rw [h.legal]
    split at hit
    · rename_i ok
      rw [ite_eq_left ok]
      split at hit
      · rename_i inside
        obtain ⟨v,read,ext⟩ := Option.bind_eq_some_iff.mp hit
        rw [ite_eq_left (h.within inside (peek_bound low read)),h.off,read,Option.bind_some]
        exact ext
      rename_i miss
      rw [ite_eq_right (h.outside miss)]
      exact hit
    rename_i bad
    rw [ite_eq_right bad]
    exact hit

private theorem put {op : Store} (h : WindowCut src dst d) (low : Low dst xs)
    (hit : @Reloc.put src d xs op x y = some ys) :
    @Reloc.put dst d xs op x y = some ys ∧ Low dst ys := by
  cases x with
  | reg | ptr => cases hit
  | lit a =>
    simp only [Reloc.put] at hit ⊢
    split at hit <;> try cases hit
    rename_i good
    obtain ⟨legalAt,inside,all⟩ := good
    have pos : 0 < op.width := by cases op <;> decide
    have last := h.allow _ (List.all_eq_true.mp all (op.width-1) (List.mem_range.mpr (by omega)))
    have bound : @offset src a + op.width ≤ dst.size := by omega
    rw [h.legal,h.off,ite_eq_left ⟨legalAt,h.within inside bound,all⟩]
    refine ⟨rfl,?_⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact bound
    exact low _ (List.mem_filter.mp old).1

private theorem act {op : Act} (h : WindowCut src dst d) (low : Low dst s.cells)
    (hit : @Reloc.act src d pc npc s op = some (pf,t)) :
    @Reloc.act dst d pc npc s op = some (pf,t) ∧ Low dst t.cells := by
  cases op <;> simp only [Reloc.act] at hit ⊢
  case core =>
    refine ⟨hit,?_⟩
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact low
  case alu =>
    refine ⟨hit,?_⟩
    split at hit <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact low
  case jump =>
    refine ⟨hit,?_⟩
    split at hit <;> try contradiction
    cases hit
    split <;> exact low
  case load =>
    split at hit <;> try contradiction
    rename_i nz
    obtain ⟨_,addr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,read,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    rw [ite_eq_left nz]
    simp only [addr,bind,Option.bind,h.fetch low read]
    exact ⟨rfl,low⟩
  case store =>
    obtain ⟨_,addr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,save,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨stored,bounded⟩ := h.put low save
    simp only [addr,bind,Option.bind,stored]
    exact ⟨rfl,bounded⟩

private theorem sites {code : List Site} (h : WindowCut src dst d) (low : Low dst s.cells)
    (hit : @Family.sites src mask d pc s code = some (pf,t)) :
    @Family.sites dst mask d pc s code = some (pf,t) ∧ Low dst t.cells := by
  induction code generalizing pc s with
  | nil => cases hit; exact ⟨rfl,low⟩
  | cons i xs ih =>
    simp only [Family.sites] at hit
    split at hit <;> try contradiction
    rename_i eq
    obtain ⟨⟨_,_⟩,step,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨one,bound⟩ := h.act low step
    simp only [Family.sites,ite_eq_left eq,one,Option.bind_some]
    exact ih bound rest

private theorem step (h : WindowCut src dst d) (low : Low dst s.cells)
    (hit : @Family.step src mask d pc s = some (pf,t)) :
    @Family.step dst mask d pc s = some (pf,t) ∧ Low dst t.cells := by
  obtain ⟨_,block,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,rows,ok⟩ := Option.bind_eq_some_iff.mp rest
  simp only [Family.step,block,bind,Option.bind,rows]
  exact h.sites low ok

theorem run (h : WindowCut src dst d) (low : Low dst s.cells)
    (hit : @Family.run src mask d pc s n = some (pf,t)) :
    @Family.run dst mask d pc s n = some (pf,t) ∧ Low dst t.cells := by
  induction n generalizing pc s with
  | zero => cases hit; exact ⟨rfl,low⟩
  | succ n ih =>
    simp only [Family.run] at hit
    obtain ⟨⟨_,_⟩,step,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨one,bound⟩ := h.step low step
    simp only [Family.run,one,Option.bind_some]
    exact ih bound rest

theorem advance (h : WindowCut src dst d) (low : Low dst c.cells)
    (hit : @Family.advance src mask d c n = some q) :
    @Family.advance dst mask d c n = some q ∧ Low dst q.cells := by
  obtain ⟨⟨pc,s⟩,run,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨ok,bound⟩ := h.run low run
  rw [Family.advance,ok,Option.map_some]
  exact ⟨rfl,bound⟩

end WindowCut

/-- Both reservation passes share the array and scratch write bounds. -/
theorem deepWrites (i : Nat) (allowed : deepWrite i = true) :
    i < Stack.Window.deep.size := by
  have bound : 0x9e40 ≤ Stack.Window.deep.size := by decide +kernel
  simp only [deepWrite,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at allowed
  omega

theorem toDeep {d : Data} {mask : Mask} {c t : Cut} {n : Nat}
    (allow : ∀ j, d.writable j = true → j < Stack.Window.deep.size)
    (low : ∀ x ∈ c.cells, x.pos+x.width ≤ Stack.Window.deep.size)
    (hit : @Family.advance Stack.Window.whole mask d c n = some t) :
    @Family.advance Stack.Window.deep mask d c n = some t :=
  (WindowCut.advance (src := Stack.Window.whole) (dst := Stack.Window.deep) ⟨rfl,by decide +kernel,allow⟩ low hit).1

end M0.Runtime.Reloc.Family.Queries.FindNext
