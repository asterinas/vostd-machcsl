import M0.Certificates.Family.Queries.FindNext.Extension

/-! Lift restricted search paths to the actual argument interpreter. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance guardWindow : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

/-- During the root lookup every store is below the caller's own argument
frame. In particular it cannot have written the parser's final slot. -/
def lowerStack (i : Nat) := decide (i < 0xce70)
def searchData (img : Image) (dt : File) : Data :=
  {Reloc.Args.data img dt with writable := lowerStack}

namespace Lower
variable {pc npc pf : PAddr} {n : Nat} {u : Model} {xs ys : Cells}

def low (xs : Cells) (old : Cells := []) := ∀ c ∈ xs, c.pos < 0xce70 ∨ c ∈ old
variable {old : Cells}

private theorem put {op : Store} {a v : Value} (h : low xs old)
    (hit : Reloc.put (searchData img dt) xs op a v = some ys) :
    Reloc.put (Reloc.Args.data img dt) xs op a v = some ys ∧ low ys old := by
  cases a with
  | reg | ptr => contradiction
  | lit va =>
    rw [Reloc.put] at hit ⊢
    split at hit <;> try contradiction
    rename_i good
    cases hit
    obtain ⟨legal,stk,writable⟩ := good
    have inside (i : Nat) (hi : i < op.width) : offset va + i < 0xce70 :=
      of_decide_eq_true (List.all_eq_true.mp writable i (List.mem_range.mpr hi))
    have allowed : (List.range op.width).all
        (fun i => (Reloc.Args.data img dt).writable (offset va + i)) = true := by
      apply List.all_eq_true.mpr
      intro i mem
      exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (inside i (List.mem_range.mp mem))))
    rw [ite_eq_left ⟨legal,stk,allowed⟩]
    refine ⟨rfl,?_⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | rest
    · have lt := inside 0 (by cases op <;> decide)
      rw [Nat.add_zero] at lt
      exact Or.inl lt
    exact h _ (List.mem_filter.mp rest).1

private theorem act {op : Act} (h : low s.cells old)
    (hit : Reloc.act (searchData img dt) pc npc s op = some (pf,u)) :
    Reloc.act (Reloc.Args.data img dt) pc npc s op = some (pf,u) ∧ low u.cells old := by
  cases op <;> rw [Reloc.act] at hit ⊢
  case core =>
    refine ⟨hit,?_⟩
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq; exact h
  case alu =>
    refine ⟨hit,?_⟩
    split at hit <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq; exact h
  case load =>
    refine ⟨hit,?_⟩
    split at hit <;> try contradiction
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; exact h
  case store =>
    obtain ⟨_,addr,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,save,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨ok,more⟩ := put h save
    exact ⟨Option.bind_eq_some_iff.mpr ⟨_,addr,Option.bind_eq_some_iff.mpr ⟨_,ok,rfl⟩⟩,more⟩
  case jump =>
    refine ⟨hit,?_⟩
    dsimp only at hit
    split at hit <;> try contradiction
    split at hit <;> cases hit <;> exact h

private theorem sites {code : List Site} (h : low s.cells old)
    (hit : Reloc.sites (searchData img dt) pc s code = some (pf,u)) :
    Reloc.sites (Reloc.Args.data img dt) pc s code = some (pf,u) ∧ low u.cells old := by
  induction code generalizing pc s with
  | nil => cases hit; exact ⟨rfl,h⟩
  | cons i xs ih =>
    rw [Reloc.sites] at hit
    split at hit <;> try contradiction
    rename_i eq
    obtain ⟨⟨_,_⟩,step,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨one,h'⟩ := act h step
    rw [Reloc.sites,ite_eq_left eq,one,Option.bind_some]
    exact ih h' rest

private theorem step (h : low s.cells old)
    (hit : Reloc.step program (searchData img dt) pc s = some (pf,u)) :
    Reloc.step program (Reloc.Args.data img dt) pc s = some (pf,u) ∧ low u.cells old := by
  obtain ⟨_,block,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,rows,ok⟩ := Option.bind_eq_some_iff.mp rest
  simp only [Reloc.step,block,bind,Option.bind,rows]
  exact sites h ok

theorem run (h : low s.cells old)
    (hit : Reloc.run program (searchData img dt) pc s n = some (pf,u)) :
    Reloc.run program (Reloc.Args.data img dt) pc s n = some (pf,u) ∧ low u.cells old := by
  induction n generalizing pc s with
  | zero => cases hit; exact ⟨rfl,h⟩
  | succ n ih =>
    rw [Reloc.run] at hit
    obtain ⟨⟨_,_⟩,head,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨one,h'⟩ := step h head
    rw [Reloc.run,one,Option.bind_some]
    exact ih h' rest

theorem initial : low (Reloc.Args.start dt).model.cells := by
  intro c mem
  change c ∈ (Reloc.Args.initial dt).cells at mem
  simp only [Reloc.Args.initial,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> simp

theorem advanceFrom {c : Cut}
    (pre : Cut.advance (searchData img dt) c n = some t) :
    Cut.advance (Reloc.Args.data img dt) c n = some t := by
  obtain ⟨⟨_,_⟩,path,rfl⟩ := Option.map_eq_some_iff.mp pre
  have ok : low c.model.cells c.model.cells := fun _ mem => Or.inr mem
  rw [Cut.advance,(run ok path).1,Option.map_some]

theorem advance
    (pre : Cut.advance (searchData img dt) (Reloc.Args.start dt) n = some t) :
    Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) n = some t := advanceFrom pre

/-- Relax only the writable stack range. Keep every guarded read so the
same argument certificate is usable on an entire family of inputs. -/
theorem masked {c : Cut}
    (pre : Family.advance mask (searchData img dt) c n = some t) :
    Family.advance mask (Reloc.Args.data img dt) c n = some t := by
  obtain ⟨⟨_,_⟩,path,rfl⟩ := Option.map_eq_some_iff.mp pre
  have sub : Frame.Allows (Reloc.Args.data img dt) lowerStack :=
    fun _ ok => Bool.or_eq_true_iff.mpr (.inl ok)
  have hit := Frame.extend (ys:=[]) sub (by rfl) path
  simp only [List.append_nil,List.filter_nil] at hit
  rw [Family.advance,hit,Option.map_some]

end Lower

end M0.Runtime.Reloc.Family.Queries.FindNext
