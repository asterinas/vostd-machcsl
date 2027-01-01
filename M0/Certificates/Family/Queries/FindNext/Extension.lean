import M0.Certificates.Family.Queries.FindNext.Sparse

/-! Lift instruction paths to a caller stack without fixing the other cells or their order. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable storeStep)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t u v : Model} {xs ys zs : Cells} {sp cur out p pc pf npc a : PAddr} {r : Regs}
  {j k len stop limit n m : Nat} {key : Fdt.Name} {x y z : Value}

/-- Compose masked execution segments while retaining the scan guard for
later RAM, topology-field and opaque-payload edits. -/
theorem maskCombine {c q t : Cut}
    (left : Family.advance mask d c m = some q)
    (right : Family.advance mask d q n = some t) :
    Family.advance mask d c (m+n) = some t := by
  obtain ⟨⟨pc,s⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp left
  rw [Family.advance,run_split,hit,Option.bind_some]
  rw [Family.advance,Cut.thaw] at right
  exact right

/-- A single composed run is a guarded trace, without additional cuts. -/
theorem traceOf {c t : Cut} {post : Cut → Prop}
    (path : Family.advance mask d c n = some t) (out : post t) :
    Family.Trace mask d post c n := by
  refine ⟨[(n,t)],by simp,path,?_,out⟩
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp path
  rw [Family.advance,Cut.thaw,Family.run,Option.map_some]
  rfl

theorem unmask {c t : Cut}
    (hit : Family.advance mask d c n = some t) : Cut.advance d c n = some t :=
  Family.Compatible.advance_ok ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩ hit

private theorem Extends.act {op : Act} (h : Extends s t)
    (hit : Reloc.act d pc npc s op = some (pf,u)) :
    ∃ v, Reloc.act d pc npc t op = some (pf,v) ∧ Extends u v := by
  cases op <;> rw [Reloc.act] at hit ⊢
  case core =>
    obtain ⟨⟨_,_⟩,ok,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    rw [h.regs,ok,Option.map_some]
    exact ⟨_,rfl,⟨rfl,h.sub,h.sep⟩⟩
  case alu =>
    split at hit
    · contradiction
    rename_i nz
    obtain ⟨_,ok,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    rw [ite_eq_right nz,h.regs,ok,Option.map_some]
    exact ⟨_,rfl,⟨rfl,h.sub,h.sep⟩⟩
  case load =>
    split at hit
    case isFalse => contradiction
    rename_i nz
    obtain ⟨a,addr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,read,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    rw [ite_eq_left nz]
    simp only [h.regs,addr,bind,Option.bind,h.fetch read]
    exact ⟨_,rfl,⟨rfl,h.sub,h.sep⟩⟩
  case store =>
    obtain ⟨_,addr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,save,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨_,written,sub,sep⟩ := h.put save
    simp only [h.regs,addr,bind,Option.bind,written]
    exact ⟨_,rfl,⟨rfl,sub,sep⟩⟩
  case jump =>
    dsimp only at hit ⊢
    split at hit <;> try contradiction
    rename_i even
    rw [ite_eq_left even]
    split <;> rename_i z
    · rw [ite_eq_left z] at hit
      cases hit
      exact ⟨_,rfl,h⟩
    rw [ite_eq_right z] at hit
    cases hit
    rw [h.regs]
    exact ⟨_,rfl,⟨rfl,h.sub,h.sep⟩⟩

private theorem Extends.sites {code : List Site} (h : Extends s t)
    (hit : Family.sites mask d pc s code = some (pf,u)) :
    ∃ v, Family.sites mask d pc t code = some (pf,v) ∧ Extends u v := by
  induction code generalizing pc s t with
  | nil => cases hit; exact ⟨_,rfl,h⟩
  | cons i xs ih =>
    rw [Family.sites] at hit
    split at hit <;> try contradiction
    rename_i eq
    obtain ⟨⟨_,_⟩,step,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,one,h'⟩ := h.act step
    have permits' : permits mask t i.act = true := by
      have same : permits mask t i.act = permits mask s i.act := by
        cases i.act <;> simp only [permits,h.regs]
      exact same.trans eq.2
    rw [Family.sites,ite_eq_left ⟨eq.1,permits'⟩,one,Option.bind_some]
    exact ih h' rest

private theorem Extends.step (h : Extends s t)
    (hit : Family.step mask d pc s = some (pf,u)) :
    ∃ v, Family.step mask d pc t = some (pf,v) ∧ Extends u v := by
  obtain ⟨_,block,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,rows,ok⟩ := Option.bind_eq_some_iff.mp rest
  simp only [Family.step,block,bind,Option.bind,rows]
  exact h.sites ok

/-- Run an instruction proof on a larger, separated stack. All facts in
the proved output remain valid, including cells touched by the callee. -/
theorem Extends.run (h : Extends s t)
    (hit : Family.run mask d pc s n = some (pf,u)) :
    ∃ v, Family.run mask d pc t n = some (pf,v) ∧ Extends u v := by
  induction n generalizing pc s t with
  | zero => cases hit; exact ⟨_,rfl,h⟩
  | succ n ih =>
    rw [Family.run] at hit
    obtain ⟨⟨_,_⟩,step,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,one,h'⟩ := h.step step
    rw [Family.run,one,Option.bind_some]
    exact ih h' rest

theorem Separate.advance {c t : Cut} (h : Separate c.cells)
    (hit : Family.advance mask d c n = some t) : Separate t.cells := by
  obtain ⟨⟨pc,s⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,other,ok⟩ := (Extends.ident (s:=c.model) h).run eq
  rw [eq] at other
  cases other
  change Separate (Cut.freeze pc s).model.cells
  rw [Cut.thaw]
  exact ok.sep

theorem Separate.arguments {t : Cut}
    (hit : Family.advance mask d (Reloc.Args.start dt) n = some t) :
    Separate t.cells := by
  apply Separate.advance _ hit
  change (Reloc.Args.initial dt).cells.Pairwise _
  simp [Reloc.Args.initial,Cell.disjoint]

end M0.Runtime.Reloc.Family.Queries.FindNext
