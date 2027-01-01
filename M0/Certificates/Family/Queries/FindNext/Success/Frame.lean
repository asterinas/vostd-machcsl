import M0.Certificates.Family.Queries.FindNext.Inspect
import M0.Certificates.Family.Queries.FindNext.Registers

/-! Transfer only the suspended caller words actually consumed by a successful lookup. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window]

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

open SkipReturn (Slot)
open Pattern (Arg Params Fact)
variable {a : SiteInfo} {w : Window} {p : Params} {r : Regs} {u : Model}
  {xs ys : Cells} {v : Value}

/-- Reuse the eight known argument registers as names for the eight
unknown callee-saved words in the suspended caller. Their values are
recovered by a simultaneous substitution when transferring the run. -/
def labels : Regs :=
  Regs.init.set 2 (.reg 19) |>.set 8 (.reg 20) |>.set 9 (.reg 21) |>.set 18 (.reg 23)
    |>.set 20 (.reg 24) |>.set 21 (.reg 25) |>.set 22 (.reg 26) |>.set 24 (.reg 27)

/-- The first four instructions of the recursive call overwrite a0 through a3
before any read. Together with the known registers they can name all twelve
callee-saved words of the suspended caller. -/
def scratch (r names : Regs) :=
  r.set 10 (names.get 10) |>.set 11 (names.get 11) |>.set 12 (names.get 12) |>.set 13 (names.get 13)

private def setup := rv_sites% KA.snapshot [FindTail.descend,rv_pc% KA.nodeFind [355]]

theorem scratchStep {mask : Mask} {d : Data} (s : Model) (names : Regs) :
    Family.step mask d FindTail.descend ⟨scratch s.regs names,s.cells⟩ =
    Family.step mask d FindTail.descend s := by
  obtain ⟨r,cs⟩ := s
  change Family.sites mask d FindTail.descend ⟨scratch r names,cs⟩ setup =
    Family.sites mask d FindTail.descend ⟨r,cs⟩ setup
  have eq : ((((scratch r names).set 10 (r.get 8)).set 11 (r.get 9)).set 12 (r.get 22)).set 13 (r.get 24) =
      (((r.set 10 (r.get 8)).set 11 (r.get 9)).set 12 (r.get 22)).set 13 (r.get 24) := by
    funext i
    by_cases h : i = 13 ∨ i = 12 ∨ i = 11 ∨ i = 10
    · rcases h with rfl|rfl|rfl|rfl <;> rfl
    simp only [not_or] at h
    obtain ⟨a,b,c,d⟩ := h
    simp only [scratch,Regs.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]
  unfold setup
  conv =>
    lhs
    rw [SkipEnter.move 10 8 (r.get 8),SkipEnter.move 11 9 (r.get 9),SkipEnter.move 12 22 (r.get 22),
      SkipEnter.move 13 24 (r.get 24),eq]
  conv =>
    rhs
    rw [SkipEnter.move 10 8 (r.get 8),SkipEnter.move 11 9 (r.get 9),SkipEnter.move 12 22 (r.get 22),
      SkipEnter.move 13 24 (r.get 24)]

theorem scratchRun {mask : Mask} {d : Data} {n : Nat} (s : Model) (names : Regs)
    (positive : 0 < n) :
    Family.run mask d FindTail.descend ⟨scratch s.regs names,s.cells⟩ n =
    Family.run mask d FindTail.descend s n := by
  cases n with
  | zero => omega
  | succ => rw [Family.run,Family.run,scratchStep]

def bind (r : Regs) (names : Regs := labels) :=
  (scratch r names).set 2 (names.get 2) |>.set 8 (names.get 8) |>.set 9 (names.get 9) |>.set 18 (names.get 18)
    |>.set 20 (names.get 20) |>.set 21 (names.get 21) |>.set 22 (names.get 22) |>.set 24 (names.get 24)

variable {names : Regs}

def placeholders : List Reg := [2,8,9,18,20,21,22,24,10,11,12,13]

def fixed : Value → Bool
  | .reg i => placeholders.contains i
  | _ => true

omit [Stack.Window] in
theorem subst (r : Regs) (ok : fixed v = true) :
    Substitution.value (bind r names) v = Substitution.value (bind Regs.init names) v := by
  cases v with
  | lit | ptr => rfl
  | reg i =>
    simp only [fixed,placeholders,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

structure Word where
  address : PAddr
  arg : Arg

abbrev Shelf := List Word

def Word.fact (q : Word) : Fact := ⟨offset q.address,8,q.arg⟩

def projection (names : Regs) (rename : Bool) (v : Value) :=
  if rename then Substitution.value (bind Regs.init names) v else v

def Word.present (q : Word) (a : SiteInfo) (p : Params) (xs : Cells) (rename : Bool) (names : Regs) : Prop :=
  fixed (q.arg.eval p) = true ∧ Safe a.stack a.cursor a.out q.address ∧
    legal q.address 8 Stack.localBank = true ∧ inStack q.address 8 = true ∧
      lookup (offset q.address) 8 xs = some (projection names rename (q.arg.eval p))

instance (q : Word) (a : SiteInfo) (p : Params) (xs : Cells) (rename : Bool) (names : Regs) :
    Decidable (q.present a p xs rename names) := by
  unfold Word.present
  infer_instance

def holds (shelf : Shelf) (a : SiteInfo) (p : Params) (xs : Cells) (rename : Bool) (names : Regs := labels) :=
  shelf.all fun q => decide (q.present a p xs rename names)

def Available (shelf : Shelf) (a : SiteInfo) (p : Params) (xs : Cells) (names : Regs := labels) : Prop :=
  ∀ q ∈ shelf, fixed (q.arg.eval p) = true ∧ Safe a.stack a.cursor a.out q.address ∧
    Slot xs q.address (Substitution.value (bind Regs.init names) (q.arg.eval p))

variable {shelf : Shelf}

theorem Available.first (ok : holds shelf a p xs true names = true) : Available shelf a p xs names := by
  intro q mem
  obtain ⟨fixed,safe,legal,stack,hit⟩ := of_decide_eq_true (List.all_eq_true.mp ok q mem)
  exact ⟨fixed,safe,legal,stack,hit⟩

theorem Available.later (ok : holds shelf a p s.cells false = true)
    (ext : Extends (Substitution.model (bind r names) s) u) : Available shelf a p u.cells names := by
  intro q mem
  obtain ⟨fixed,safe,legal,stack,hit⟩ := of_decide_eq_true (List.all_eq_true.mp ok q mem)
  refine ⟨fixed,safe,?_⟩
  rw [←subst (names:=names) r fixed]
  exact ext.word ⟨legal,stack,hit⟩

theorem Available.keep (h : Available shelf a p xs names) (safe : Keeps xs ys a.stack a.cursor a.out) :
    Available shelf a p ys names :=
  fun q mem => ⟨(h q mem).1,(h q mem).2.1,safe _ _ (h q mem).2.1 (h q mem).2.2⟩

/-- The caller's scratch registers are unconstrained. The substitution
is invisible on the live registers, all of which the seed overwrites. -/
private theorem unchanged (r : Regs) :
    Substitution.model (bind r names) (seed a.stack a.cursor a.out a.key j limit) =
      Substitution.model (scratch r names) (seed a.stack a.cursor a.out a.key j limit) := by
  have eq : Substitution.regs (bind r names) (seed a.stack a.cursor a.out a.key j limit).regs =
      Substitution.regs (scratch r names) (seed a.stack a.cursor a.out a.key j limit).regs := by
    simp only [seed,Substitution.set,Substitution.value]
    change ((((((((bind r names).set 2 _).set 8 _).set 9 _).set 18 _).set 20 _).set 21 _).set 22 _).set 24 _ = _
    funext i
    simp only [bind,Regs.set,Substitution.regs,Regs.init,Substitution.value]
    by_cases key : i = 24 ∨ i = 22 ∨ i = 21 ∨ i = 20 ∨ i = 18 ∨ i = 9 ∨ i = 8 ∨ i = 2
    · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    simp only [not_or] at key
    obtain ⟨x,y,z,d,e,f,g,h⟩ := key
    simp only [ite_eq_right x,ite_eq_right y,ite_eq_right z,ite_eq_right d,
      ite_eq_right e,ite_eq_right f,ite_eq_right g,ite_eq_right h]
  unfold Substitution.model
  rw [eq]
  rfl

def enter (w : Window) (shelf : Shelf) : Pattern.ISA.Snapshot :=
  {w.initial with cells := w.initial.cells ++ shelf.map Word.fact}

theorem extend (args : Ready s a.stack a.cursor a.out a.key j limit)
    (sep : Separate s.cells) (saved : Available shelf a p s.cells names)
    (ptr : w.ptr.eval p = .ptr (SkipTail.addr j)) (left : w.left.eval p = .lit (SkipTail.addr (limit-j)))
    (stack : w.stack = a.stack) (cur : w.cursor = a.cursor) (out : w.out = a.out)
    (key : w.key = a.key) :
    Extends (Substitution.model (bind s.regs names) ((enter w shelf).state.eval p)) ⟨scratch s.regs names,s.cells⟩ := by
  have eq : w.initial.state.eval p = seed a.stack a.cursor a.out a.key j limit := by
    have pre := congrArg Cut.model (Window.initial_eq ptr left)
    rw [Pattern.ISA.Snapshot.cut,Cut.thaw,Cut.thaw,stack,cur,out,key] at pre
    exact pre
  have base : Extends (Substitution.model (bind s.regs names) (w.initial.state.eval p))
      ⟨scratch s.regs names,s.cells⟩ := by
    rw [eq,unchanged]
    have live : Ready ⟨scratch s.regs names,s.cells⟩ a.stack a.cursor a.out a.key j limit :=
      ⟨args.stack,args.result,args.cursor,args.device,args.count,args.child,args.path,args.width,args.pos⟩
    exact live.refine sep
  refine ⟨base.regs,?_,sep⟩
  intro c mem
  change c ∈ List.map (Substitution.cell (bind s.regs names))
    (((w.initial.cells ++ shelf.map Word.fact).map (Pattern.Fact.eval p))) at mem
  rw [List.map_append,List.map_append] at mem
  rcases List.mem_append.mp mem with first|rest
  · exact base.sub first
  obtain ⟨_,more,rfl⟩ := List.mem_map.mp rest
  obtain ⟨_,fact,rfl⟩ := List.mem_map.mp more
  obtain ⟨q,qs,rfl⟩ := List.mem_map.mp fact
  change Cell.mk (offset q.address) 8 (Substitution.value (bind s.regs names) (q.arg.eval p)) ∈ s.cells
  rw [subst _ ((saved q qs).1)]
  exact member (saved q qs).2.2.known

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
