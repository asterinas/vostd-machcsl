import M0.Certificates.Family.Queries.FindNext.Retain

/-! Transfer an isolated name comparison to the live register file and caller stack. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable storeStep)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t u v : Model} {xs ys zs : Cells} {sp cur out p pc pf npc a : PAddr} {r : Regs}
  {j k len stop limit n m : Nat} {key : Fdt.Name} {x y z : Value}

open SkipReturn.Search (Context Parent value Live)
open SkipEnter.Function (callerOf)
open private M0.Runtime.Reloc.Family.Substitution.lookup from M0.Certificates.Family.Substitution

variable {target : Key} {σ : Regs}

omit [Stack.Window] in
theorem Extends.get (h : Extends (Substitution.model σ s) t) {rd : BitVec 5}
    (known : s.regs.get rd = x) : t.regs.get rd = Substitution.value σ x := by
  rw [h.regs,Substitution.model,Substitution.get,known]

theorem Extends.word (h : Extends (Substitution.model σ s) t)
    (known : Slot s.cells a x) : Slot t.cells a (Substitution.value σ x) :=
  h.slot ⟨known.legalAt,known.stack,M0.Runtime.Reloc.Family.Substitution.lookup σ known.known⟩

theorem Extends.position (h : Extends (Substitution.model σ s) t)
    (pos : SkipEnter.Position s.cells cur j len) : SkipEnter.Position t.cells cur j len :=
  ⟨h.word pos.ptr,h.word pos.left⟩

private theorem liveValue (h : Extends (Substitution.model σ s) t) (i : Fin 13)
    (live : Live s.cells sp cur out i) :
    Live t.cells sp cur out i ∧ value t.cells sp i = Substitution.value σ (value s.cells sp i) := by
  obtain ⟨legal,stack,found,other⟩ := live
  have ok : Slot s.cells (SkipReturn.Search.slot sp i) (value s.cells sp i) := by
    refine ⟨legal,stack,?_⟩
    unfold value
    cases eq : lookup (offset (SkipReturn.Search.slot sp i)) 8 s.cells with
    | some => rfl
    | none => rw [eq] at found; exact False.elim ((by decide : false ≠ true) found)
  have tSlot := h.word ok
  refine ⟨⟨legal,stack,?_,other⟩,?_⟩
  · rw [tSlot.known]; rfl
  rw [value,tSlot.known]; rfl

theorem Extends.pending (h : Extends (Substitution.model σ s) t)
    (p : Pending d s.cells sp cur out (callerOf s FindTail.miss) target) :
    Pending d t.cells sp cur out (callerOf t FindTail.miss) target := by
  have saved (i : Fin 13) := liveValue h i (p.live i)
  refine ⟨⟨rfl,h.get (rd:=8) (x:=.lit out) p.result,p.writable,p.separate,
    fun i => (saved i).1,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [(saved 0).2,p.link]; rfl
  · rw [(saved 1).2,p.base]; rfl
  · rw [(saved 2).2,p.cursor]; rfl
  · rw [(saved 5).2,p.count]; rfl
  · rw [(saved 6).2,p.child]; rfl
  · rw [(saved 3).2,p.device]; rfl
  · rw [(saved 7).2,p.path]; rfl
  · rw [(saved 9).2,p.width]; rfl

theorem Extends.called (h : Extends (Substitution.model σ s) t)
    (call : Called d s sp cur out target j limit) :
    Called d t sp cur out target j limit :=
  ⟨⟨h.get call.entry.stack,h.get call.entry.cursor,h.get call.entry.ret,h.position call.entry.pos⟩,
    h.get call.device,h.pending call.pending⟩

/-- The parent property slice is passed through every rejected sibling.
The matched /memory node needs it to resolve inherited cell widths. -/
def parentSlice (r : Regs) := (r.get 19,r.get 26)

def savedSlice (xs : Cells) (sp : PAddr) := (value xs sp 4,value xs sp 11)

theorem parentRestored (h : Parent s xs sp cur out) :
    parentSlice s.regs = savedSlice xs sp :=
  Prod.ext h.parentPtr h.parentSize

/-- A search proof starts in the small model. It is independent of the
preceding child's register temporaries and stack contents. -/
def Rejected (mask : Mask) (d : Data) (sp cur out : PAddr) (key : Key) (j limit : Nat) : Prop :=
  ∃ n s, Family.run mask (guarded d sp cur out) FindTail.descend (seed sp cur out key j limit) n =
    some (KA.skipNode,s) ∧ Called d s sp cur out key j limit ∧
    savedSlice s.cells sp = parentSlice Regs.init

/-- Substitute the incoming register variables and transfer the search
proof to the actual live stack. The restored cursor is unchanged at the
call, allowing the skip_current_node contract to consume the whole node. -/
theorem Ready.call (h : Ready s sp cur out target j limit) (sep : Separate s.cells)
    (fixed : Independent d) (rejected : Rejected mask d sp cur out target j limit) :
    ∃ n t, Family.run mask d FindTail.descend s n = some (KA.skipNode,t) ∧
      Called d t sp cur out target j limit ∧ Keeps s.cells t.cells sp cur out ∧
      savedSlice t.cells sp = parentSlice s.regs := by
  obtain ⟨n,q,path,call,saved⟩ := rejected
  have inst := Substitution.run s.regs (d:=guarded d sp cur out) (fixed _) path
  obtain ⟨v,run,live,kept⟩ := h.lift sep inst
  refine ⟨n,v,run,live.called call,kept,?_⟩
  change (value q.cells sp 4,value q.cells sp 11) = (.reg 19,.reg 26) at saved
  obtain ⟨ptr,left⟩ := Prod.mk.inj saved
  unfold savedSlice
  rw [(liveValue live 4 (call.pending.live 4)).2,(liveValue live 11 (call.pending.live 11)).2,ptr,left]
  rfl

end M0.Runtime.Reloc.Family.Queries.FindNext
