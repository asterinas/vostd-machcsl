import M0.Certificates.Family.Queries.FindNext.Spec

/-! Preservation of suspended frames through sparse sibling comparisons. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window]

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

open SkipReturn (Slot Clear)
variable {sp cur out a pc pf : PAddr} {r : Regs} {d : Data}
  {xs ys zs : Cells} {u v : Model} {key : Key} {n : Nat}

/-- A recursive search writes in its own frame, the result area and
the two stream words. The suspended outer frame is read-only. -/
def permit (sp cur out : PAddr) (i : Nat) :=
  decide (i < offset ((sp+80)+336)) ||
  decide (offset (cur+0) ≤ i ∧ i < offset (cur+8)+8) ||
  decide (offset (out+0) ≤ i ∧ i < offset (out+0)+56)

def guarded (d : Data) (sp cur out : PAddr) : Data :=
  {d with writable := fun i => d.writable i && permit sp cur out i}

def Safe (sp cur out a : PAddr) : Prop :=
  Frame.outside (permit sp cur out) ⟨offset a,8,.lit 0⟩ = true ∧
  offset (sp+72)+8 ≤ offset a ∧ Clear sp cur a ∧
  Cell.disjoint ⟨offset (out+0),8,.lit 0⟩ ⟨offset a,8,.lit 0⟩ = true

instance (sp cur out a : PAddr) : Decidable (Safe sp cur out a) := by
  unfold Safe Clear
  infer_instance

def Keeps (xs ys : Cells) (sp cur out : PAddr) : Prop :=
  ∀ a x, Safe sp cur out a → Slot xs a x → Slot ys a x

theorem Keeps.refl : Keeps xs xs sp cur out := fun _ _ _ h => h
theorem Keeps.trans (left : Keeps xs ys sp cur out) (right : Keeps ys zs sp cur out) :
    Keeps xs zs sp cur out := fun a x ok h => right a x ok (left a x ok h)

theorem Keeps.reject (safe : SkipReturn.Protects xs ys sp cur) :
    Keeps xs (SkipReturn.Search.rejected ys out) sp cur out :=
  fun a x ok h => (safe a x ok.2.1 ok.2.2.1 h).put _ ok.2.2.2

theorem allow : Frame.Allows d (guarded d sp cur out).writable :=
  fun _ h => (Bool.and_eq_true_iff.mp h).1

theorem Ready.lift (h : Ready s sp cur out key j limit) (sep : Separate s.cells)
    (hit : Family.run mask (guarded d sp cur out) pc
      (Substitution.model s.regs (seed sp cur out key j limit)) n = some (pf,u)) :
    ∃ v, Family.run mask d pc s n = some (pf,v) ∧ Extends u v ∧ Keeps s.cells v.cells sp cur out := by
  let start := Substitution.model s.regs (seed sp cur out key j limit)
  have path (cs : Cells) (ok : Frame.covers (guarded d sp cur out).writable start.cells u.cells cs = true) :
      Family.run mask d pc {start with cells := start.cells ++ cs} n =
        some (pf,{u with cells := u.cells ++ cs.filter (Frame.outside (guarded d sp cur out).writable)}) :=
    Frame.extend allow ok hit
  have one := path [] rfl
  simp only [List.append_nil,List.filter_nil] at one
  obtain ⟨v,run,live⟩ := (h.refine sep).run one
  refine ⟨_,run,live,?_⟩
  intro a x safe cell
  let c : Cell := ⟨offset a,8,x⟩
  have guard : Frame.outside (guarded d sp cur out).writable c = true := by
    refine Bool.and_eq_true_iff.mpr ⟨rfl,List.all_eq_true.mpr ?_⟩
    intro i mem
    have off := List.all_eq_true.mp (Bool.and_eq_true_iff.mp safe.1).2 i mem
    simp only [Bool.not_eq_true'] at off
    change permit sp cur out (offset a + i) = false at off
    change (Bool.not (d.writable (offset a + i) && permit sp cur out (offset a + i))) = true
    rw [off,Bool.and_false]; rfl
  have apart : Frame.separate start.cells c = true := by
    simp only [Frame.separate,start,Substitution.model,seed,List.map_cons,List.map_nil,
      List.all_cons,List.all_nil,Bool.and_eq_true]
    exact ⟨safe.2.2.1.2.1,safe.2.2.1.2.2,trivial⟩
  have extra : Extends {start with cells := start.cells ++ [c]} s := by
    refine ⟨(h.refine sep).regs,List.append_subset.mpr ⟨(h.refine sep).sub,?_⟩,sep⟩
    intro y mem
    obtain rfl := List.mem_singleton.mp mem
    exact member cell.known
  have code := path [c] (by simp only [Frame.covers,List.all_cons,List.all_nil,apart,guard];rfl)
  obtain ⟨w,other,final⟩ := extra.run code
  rw [run] at other
  cases other
  refine ⟨cell.legalAt,cell.stack,?_⟩
  have m : c ∈ u.cells ++ [c].filter (Frame.outside (guarded d sp cur out).writable) :=
    List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_self,guard⟩)
  exact final.sep.lookupOf (by decide) (final.sub m)

end M0.Runtime.Reloc.Family.Queries.FindNext
