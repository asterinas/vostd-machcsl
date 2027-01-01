import M0.Certificates.Family.Queries.FindNext.Reservations.Close
import M0.Certificates.Family.Queries.FindNext.Success.Frame

/-! Resume the caller at the common find_node epilogue. The two lookups
return null in different stack slots. All scratch registers and cells
outside the explicitly requested spill words are arbitrary. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipReturn (Slot)
open Pattern (Arg Params Fact)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

local instance activeReserveResume : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k limit depth stop m n : Nat}
  {s u : Model} {t q : Cut} {a : SiteInfo} {p : Params} {xs ys : Cells}

open Success (Shelf Word Available)

variable {shelf : Shelf} {r : Regs} {v : Value} {d : Data}

/-- The caller's s9, s10 and s11 survive in spill slots. Use the three
known registers as names for these values during the sparse execution. -/
def subst (r : Regs) : Regs :=
  r.set 2 (.reg 25) |>.set 8 (.reg 26) |>.set 9 (.reg 27)

def stable : Value → Bool
  | .reg i => [2,8,9].contains i
  | _ => true

def usable (shelf : Shelf) (p : Params) : Bool :=
  shelf.all fun q => stable (q.arg.eval p)

private theorem stable_value (r : Regs) (ok : stable v = true) :
    Substitution.value (subst r) v =
      Substitution.value (Success.bind Regs.init (subst Regs.init)) v := by
  cases v with
  | lit | ptr => rfl
  | reg i =>
    simp only [stable,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> rfl

theorem nextShelf (ok : Success.holds shelf a p s.cells false = true)
    (known : usable shelf p = true)
    (ext : Extends (Substitution.model (subst r) s) u) :
    Available shelf a p u.cells (subst Regs.init) := by
  intro q mem
  obtain ⟨fixed,safe,legal,stack,hit⟩ := of_decide_eq_true (List.all_eq_true.mp ok q mem)
  refine ⟨fixed,safe,?_⟩
  rw [←stable_value r (List.all_eq_true.mp known q mem)]
  exact ext.word ⟨legal,stack,hit⟩

def regs (a : SiteInfo) : Regs :=
  Regs.init.set 2 (.lit ((a.stack+80)+336)) |>.set 8 (.lit a.out) |>.set 9 (.lit a.cursor)

def resume (a : SiteInfo) (shelf : Shelf) : Pattern.ISA.Snapshot :=
  ⟨FindTail.restore,List.ofFn fun i : Fin 32 => Arg.const (regs a (BitVec.ofFin i)),
    ⟨offset (a.out+0),8,Arg.const (.lit 0)⟩ :: shelf.map Word.fact⟩

private theorem Back.regsOk (back : Back a s) :
    Substitution.regs (subst s.regs) (regs a) = s.regs := by
  simp only [regs,Substitution.set,Substitution.value]
  change ((((subst s.regs).set 2 _).set 8 _).set 9 _) = s.regs
  have eq : (((subst s.regs).set 2 (.lit ((a.stack+80)+336))).set 8 (.lit a.out)).set 9 (.lit a.cursor) =
      ((s.regs.set 2 (.lit ((a.stack+80)+336))).set 8 (.lit a.out)).set 9 (.lit a.cursor) := by
    funext i
    simp only [subst,Regs.set]
    by_cases key : i = 9 ∨ i = 8 ∨ i = 2
    · rcases key with rfl|rfl|rfl <;> rfl
    obtain ⟨x,y,z⟩ := show i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 2 from by simpa only [not_or] using key
    simp only [ite_eq_right x,ite_eq_right y,ite_eq_right z]
  rw [eq,SkipProperty.clearSet back.pcStack,SkipProperty.clearSet back.dst,
    SkipProperty.clearSet back.cur]

theorem Back.extend (back : Back a s) (sep : Separate s.cells)
    (held : Available shelf a p s.cells (subst Regs.init))
    (known : usable shelf p = true) :
    Extends (Substitution.model (subst s.regs) ((resume a shelf).state.eval p)) s := by
  have eq : ((resume a shelf).state.eval p).regs = regs a := by
    funext i
    have hi : i.toNat < 32 := i.isLt
    simp only [resume,Pattern.ISA.Snapshot.state,Pattern.State.eval,Pattern.Bank.eval]
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn,
      Option.getD_some,Arg.const_eval]
    rfl
  refine ⟨?_,?_,sep⟩
  · change s.regs = Substitution.regs (subst s.regs) _
    rw [eq,back.regsOk]
  intro c mem
  simp only [Substitution.model,resume,Pattern.ISA.Snapshot.state,Pattern.State.eval,
    List.map_cons,List.mem_cons] at mem
  rcases mem with rfl|more
  · change Cell.mk (offset (a.out+0)) 8
      (Substitution.value _ ((Arg.const (.lit 0)).eval p)) ∈ s.cells
    rw [Arg.const_eval]
    exact member back.zero.known
  obtain ⟨_,ms,rfl⟩ := List.mem_map.mp more
  obtain ⟨_,fact,rfl⟩ := List.mem_map.mp ms
  obtain ⟨q,qs,rfl⟩ := List.mem_map.mp fact
  change Cell.mk (offset q.address) 8 (Substitution.value (subst s.regs) (q.arg.eval p)) ∈ s.cells
  rw [stable_value _ (List.all_eq_true.mp known q qs)]
  exact member (held q qs).2.2.known

end M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
