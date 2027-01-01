import M0.Certificates.Family.Queries.SkipReturn.Search.Link
import M0.Certificates.Family.Queries.Framed

/-! Use a sparse stack with any reachable caller frame, including byte loads and partial overwrites. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable storeStep)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t u v : Model} {xs ys zs : Cells} {sp cur out p pc pf npc a : PAddr} {r : Regs}
  {j k len stop limit n m : Nat} {key : Fdt.Name} {x y z : Value}

/-- Every retained stack fact owns a distinct byte range. -/
def Separate (cs : Cells) := cs.Pairwise (fun a b => a.disjoint b = true)

section
omit [Stack.Window]

theorem Separate.put (sep : Separate xs) (c : Cell) : Separate (c.put xs) := by
  exact List.pairwise_cons.mpr
    ⟨fun _ mem => (List.mem_filter.mp mem).2,List.Pairwise.filter _ sep⟩

theorem member {i w : Nat} (ok : lookup i w xs = some x) : Cell.mk i w x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons c cs ih =>
    rw [lookup] at ok
    split at ok
    · rename_i h
      rcases c with ⟨p,m,u⟩
      simp only [Option.some.injEq] at ok
      obtain ⟨rfl,rfl⟩ := h
      rw [←ok]
      exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih ok)

theorem Separate.lookupOf {i w : Nat} (sep : Separate ys)
    (pos : 0 < w) (mem : Cell.mk i w x ∈ ys) : lookup i w ys = some x := by
  induction ys with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rw [lookup]
    rcases List.mem_cons.mp mem with same|later
    · rw [←same,ite_eq_left ⟨rfl,rfl⟩]
    have apart := head _ later
    rw [ite_eq_right]
    · exact ih tail later
    simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq] at apart
    omega

private theorem narrowMember {i : Nat} (ok : narrow i xs = some x) :
    ∃ c ∈ xs, (c.pos ≤ i ∧ i < c.pos+c.width) ∧
      Value.unary (fun v => (nthByte (trunc c.width v) (i-c.pos)).setWidth 64) c.value = some x := by
  induction xs with
  | nil => contradiction
  | cons c cs ih =>
    rw [narrow] at ok
    split at ok
    · exact ⟨c,List.mem_cons_self,by assumption,ok⟩
    obtain ⟨c,mem,more⟩ := ih ok
    exact ⟨c,List.mem_cons_of_mem _ mem,more⟩

private theorem Separate.narrowOf {c : Cell} {i : Nat} (sep : Separate ys)
    (mem : c ∈ ys) (idx : c.pos ≤ i ∧ i < c.pos+c.width)
    (hit : Value.unary (fun v => (nthByte (trunc c.width v) (i-c.pos)).setWidth 64) c.value = some x) :
    narrow i ys = some x := by
  induction ys with
  | nil => contradiction
  | cons b cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rw [narrow]
    rcases List.mem_cons.mp mem with same|later
    · rw [←same,ite_eq_left idx]; exact hit
    have apart := head _ later
    rw [ite_eq_right]
    · exact ih tail later
    simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq] at apart
    omega

theorem Separate.peekOf (sep : Separate ys) (sub : xs ⊆ ys) {i w : Nat} (pos : 0 < w)
    (ok : peek i w xs = some x) : peek i w ys = some x := by
  unfold peek at *
  split at ok <;> rename_i h
  · obtain ⟨c,mem,idx,hit⟩ := narrowMember ok
    rw [ite_eq_left h]
    exact sep.narrowOf (sub mem) idx hit
  rw [ite_eq_right h]
  exact sep.lookupOf pos (sub (member ok))

end

/-- The larger model keeps all registers and every established stack fact.
It may have more live cells, in arbitrary order. -/
structure Extends (s t : Model) : Prop where
  regs : t.regs = s.regs
  sub : s.cells ⊆ t.cells
  sep : Separate t.cells

omit [Stack.Window] in
theorem Extends.ident (h : Separate s.cells) : Extends s s := ⟨rfl,fun _ h => h,h⟩

theorem Extends.slot (h : Extends s t) (slot : Slot s.cells a x) : Slot t.cells a x :=
  ⟨slot.legalAt,slot.stack,h.sep.lookupOf (by decide) (h.sub (member slot.known))⟩

theorem Extends.fetch {op : Load} (h : Extends s t)
    (ok : Reloc.fetch d s.cells op x = some y) : Reloc.fetch d t.cells op x = some y := by
  cases x with
  | reg => contradiction
  | ptr => exact ok
  | lit a =>
    rw [Reloc.fetch] at ok ⊢
    split at ok <;> rename_i l
    · rw [ite_eq_left l]
      split at ok <;> rename_i st
      · obtain ⟨u,read,ext⟩ := Option.bind_eq_some_iff.mp ok
        rw [ite_eq_left st,h.sep.peekOf h.sub (by cases op <;> decide) read,Option.bind_some]
        exact ext
      rw [ite_eq_right st]; exact ok
    rw [ite_eq_right l]; exact ok

omit [Stack.Window] in
private theorem putSub (h : xs ⊆ ys) (b : Cell) : b.put xs ⊆ b.put ys := by
  intro c mem
  simp only [Cell.put,List.mem_cons,List.mem_filter] at *
  exact mem.imp_right fun ⟨m,eq⟩ => ⟨h m,eq⟩

theorem Extends.put {op : Store} (h : Extends s t)
    (ok : Reloc.put d s.cells op x y = some zs) :
    ∃ cs, Reloc.put d t.cells op x y = some cs ∧ zs ⊆ cs ∧ Separate cs := by
  cases x with
  | reg | ptr => contradiction
  | lit a =>
    rw [Reloc.put] at ok ⊢
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [ite_eq_left good]
    exact ⟨_,rfl,putSub h.sub _,h.sep.put _⟩

end M0.Runtime.Reloc.Family.Queries.FindNext
