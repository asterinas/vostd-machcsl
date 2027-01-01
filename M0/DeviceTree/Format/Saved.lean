import M0.DeviceTree.Format.Run
import M0.Certificates.Family.Queries.FindNext.Finish

/-! Check the caller's saved return address and spill slots once on the
opening template. The remaining snapshot values may depend on the file. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

variable {doc : Document} {fill : Fill} {f : Field} {p : Hole} {t : Token}

namespace Library

variable {target : Name} {v : Visit} {vs : List Visit} {leading : Bool}

local instance savedWindow : Stack.Window := .whole

variable {a : FindNext.SiteInfo} {lib : FindNext.Library} {x : FindNext.Opening}
  {img : Image} {rs : Resources} {select : Nat → Bool}

variable {o : Outcome} {g : Gap}

open SkipReturn.Search (value slot)

/-- Preserve fixed symbolic values. The register marker cannot pass a
test for the literal return PC, but still records an occupied slot. -/
def placeholder (c : Pattern.Fact) : Cell :=
  ⟨c.pos,c.width,c.value.fixed.getD (.reg 0)⟩

private theorem slot_present {facts : Pattern.Facts} {pos : Nat}
    (ok : (Reloc.lookup pos 8 (facts.map placeholder)).isSome = true) :
    ∃ arg, Pattern.lookup pos 8 facts = some arg ∧
      Reloc.lookup pos 8 (facts.map placeholder) = some (arg.fixed.getD (.reg 0)) := by
  induction facts with
  | nil => cases ok
  | cons c facts ih =>
    simp only [List.map_cons,Reloc.lookup,placeholder,Pattern.lookup] at ok ⊢
    split at ok
    · rename_i yes
      rw [ite_eq_left yes,ite_eq_left yes]
      exact ⟨_,rfl,rfl⟩
    rename_i no
    rw [ite_eq_right no,ite_eq_right no]
    exact ih ok

structure Saved (x : FindNext.Opening) (a : FindNext.SiteInfo) (img : Image) : Prop where
  site : Site a img
  checked : x.checked = true
  frame : FindNext.FrameOK a (x.final.state.cells.map placeholder)
  write : ∀ dt, FindTail.Frame (FindNext.searchData img dt) a.cursor a.out

theorem Saved.evaluated (saved : Saved x a img) (p : Pattern.Params) :
    FindNext.FrameOK a (x.final.cut p).model.cells := by
  rw [Pattern.ISA.Snapshot.cut,Cut.thaw]
  obtain ⟨out,resume,slots⟩ := saved.frame
  refine ⟨out,?_,?_⟩
  · obtain ⟨arg,known,stored⟩ := slot_present (slots 0).2.2.2
    unfold value at resume ⊢
    rw [stored] at resume
    have fixed : arg.fixed = some (.lit FindNext.resume) := by
      cases eq : arg.fixed with
      | none => rw [eq] at resume;cases resume
      | some val => rw [eq] at resume;exact congrArg some resume
    have read := (Pattern.lookup_ok p known).trans (congrArg some (Pattern.Arg.fixed_ok p fixed))
    exact congrArg (fun v => v.getD (.lit 0)) read
  intro i
  obtain ⟨safe,legal,stack,present⟩ := slots i
  obtain ⟨arg,known,_⟩ := slot_present present
  exact ⟨safe,legal,stack,Option.isSome_iff_exists.mpr ⟨_,Pattern.lookup_ok p known⟩⟩

theorem Saved.boundary (saved : Saved x a img) (ok : x.accepts a img dt mask = true) :
    FindNext.FrameOK a (x.boundary a dt).model.cells := by
  unfold FindNext.Opening.accepts at ok
  split at ok
  · cases ok
  rename_i p params
  rw [FindNext.Opening.boundary,params]
  exact saved.evaluated p

end Library

end M0.Runtime.Fdt.Format
