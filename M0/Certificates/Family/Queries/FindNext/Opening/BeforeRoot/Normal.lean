import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Prefix

/-! The temporary registers are dead after the first NOP loop.
Expose the four words used by the root name reader. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {start j k limit stop len : Nat}

open Padding (Pads)


private def scratch (i : Reg) :=
  i = 0#5 ∨ i = 5 ∨ i = 6 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17

private instance (i : Reg) : Decidable (scratch i) := by unfold scratch; infer_instance

def atName (base : Model) (extra : Regs) (start pos limit : Nat) : Model :=
  let initial : Regs := fun i => if scratch i then extra i else base.regs i
  let r := (initial.set 21 (.ptr (addr pos))).set 23 (.lit (addr (limit-start)))
  ⟨(r.set 25 (.lit (addr (pos-start)))).set 27 (.lit (addr (limit-pos-4))),base.cells⟩

omit [Stack.Window] in
theorem Current.eq (h : Current t start j limit) (same : Stable (loaded s start limit) t) :
    t = atName s t.regs start j limit := by
  have he : t.regs = (atName s t.regs start j limit).regs := by
    funext i
    by_cases eq : i = 27
    · subst i; exact h.left
    by_cases b : i = 25
    · subst i; exact h.consumed
    by_cases c : i = 23
    · subst i; exact h.total
    by_cases d : i = 21
    · subst i; exact h.pointer
    simp only [atName,Regs.set,eq,b,c,d,ite_false]
    split
    · rfl
    rename_i remain
    unfold scratch at remain
    simp only [not_or] at remain
    obtain ⟨zero,u,v,w,x,y,z,p,q⟩ := remain
    have old := same.2 i u v w x y z p q d b eq
    simp only [Regs.get,zero,loaded,Regs.set,c,w,ite_false] at old
    exact old
  exact congr (congrArg Model.mk he) same.1

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
