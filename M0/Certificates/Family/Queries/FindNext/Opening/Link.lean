import M0.Certificates.Family.Queries.FindNext.Opening.Padding.Loop

/-! Transfer a static prologue into a structural root property traversal
and keep only the suspended words needed by the selected match. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipProperty (ABI)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {j k limit stop len : Nat}

open Success (Shelf Available)
open SkipEnter.Properties (Items)

macro "check_root_space " specialize:tactic : tactic => `(tactic|
  (constructor
   · intro parent
     constructor
     constructor
     all_goals try simp only [RootFields.abi]
     all_goals try (unfold SkipTail.Writable; $specialize)
     all_goals decide +kernel
   · constructor
     all_goals try (unfold SkipTail.Writable; $specialize)
     all_goals decide +kernel))

local instance (base cur x : PAddr) : Decidable (SkipReturn.Clear base cur x) := by
  unfold SkipReturn.Clear
  infer_instance

def clear (a : SiteInfo) (shelf : Shelf) : Bool :=
  shelf.all fun q => decide (offset (sp a+160+32) ≤ offset q.address ∧
    SkipReturn.Clear (sp a) a.cursor q.address)

theorem Padding.Saved.available {shelf : Shelf} {p : Pattern.Params} {names : Regs}
    (kept : Padding.Saved s t a) (ok : clear a shelf = true)
    (slot : Available shelf a p s.cells names) :
    Available shelf a p t.cells names := by
  intro q mem
  obtain ⟨hi,apart⟩ := of_decide_eq_true (List.all_eq_true.mp ok q mem)
  exact ⟨(slot q mem).1,(slot q mem).2.1,kept _ _ hi apart (slot q mem).2.2⟩

structure Fields (dt : File) (mask : Mask) (limit j stop : Nat) : Prop where
  items : Items dt mask limit true j stop
  room : stop+4 ≤ limit
  childTag : Word dt mask stop 1

omit [Stack.Window] in
private theorem Fields.tag (fields : Fields dt mask limit j stop) :
    Word dt mask j 1 ∨ Word dt mask j 3 := by
  obtain ⟨items,_,tag⟩ := fields
  cases items with
  | done => exact .inl tag
  | more _ item _ => exact .inr item.tag

theorem Fields.walk {base t : Cut} {n start : Nat} {total before : PAddr}
    (pads : Padding.Pads dt mask start j)
    (fields : Fields dt mask limit j stop) (src : Source d dt)
    (ro : SkipReturn.MaskLiteral d) (desc : SkipProperty.Descriptor d dt)
    (space : Space d a) (small : limit < 2^63)
    (path : Family.advance mask d base n = some t)
    (pc : t.pc = Padding.enter) (pre : Padding.Entry t.model a start limit total before) :
    ∃ m u, Family.advance mask d base m = some u ∧ u.pc = FindTail.descend ∧
      Ready u.model a.stack a.cursor a.out a.key stop limit ∧
      parentSlice u.model.regs = (.ptr (addr j),.lit (addr (limit-j))) ∧
      Padding.Saved t.model u.model a := by
  have bound := fields.items.bound
  have room := fields.room
  obtain ⟨m,s,head,live,pos,parent,save⟩ :=
    Padding.run src pads space (by omega) small fields.tag pre
  obtain ⟨k,v,loop,ready,kept⟩ :=
    run fields.items src ro desc space (by omega) room fields.childTag live pos
  have body : Family.advance mask d t (m+k) = some (Cut.freeze FindTail.descend v) := by
    rw [Family.advance,pc,run_split,head,Option.bind_some]
    change (Family.run mask d test s k).map _ = _
    rw [loop,Option.map_some]
  refine ⟨_,_,maskCombine path body,rfl,?_⟩
  rw [Cut.thaw]
  exact ⟨ready,kept.parent.trans parent,save.trans (t:=s) (u:=v) kept.slots⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
