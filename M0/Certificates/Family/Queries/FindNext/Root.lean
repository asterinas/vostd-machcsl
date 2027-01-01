import M0.Certificates.Family.Queries.FindNext.Inspect
import M0.Certificates.Family.Queries.FindTail.Link

/-! Restore the outer lookup frame and take the actual missing /chosen branch. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance rootWindow : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

open SkipReturn (Slot)
open SkipReturn.Search (slot value restoreStep)
variable {a : SiteInfo} {x : Opening} {lib : Library} {select : Nat → Bool}
  {ys zs : Cells} {d : Data} {u : Model}

def SiteInfo.outer (a : SiteInfo) := a.stack+336
def resume := rv_pc% KA.chosen [22]
def failure := rv_pc% KA.chosen [47]

def FrameOK (a : SiteInfo) (xs : Cells) : Prop :=
  (a.outer+80)+336+8 = a.out+0 ∧ value xs a.outer 0 = .lit resume ∧
  ∀ i : Fin 13, let p := slot a.outer i
    Safe a.stack a.cursor a.out p ∧ legal p 8 Stack.localBank = true ∧
      inStack p 8 = true ∧ (lookup (offset p) 8 xs).isSome = true

instance (a : SiteInfo) (xs : Cells) : Decidable (FrameOK a xs) := by
  unfold FrameOK
  infer_instance

private theorem FrameOK.slotAt (ok : FrameOK a ys) (kept : Keeps ys zs a.stack a.cursor a.out)
    (i : Fin 13) : Slot zs (slot a.outer i) (value ys a.outer i) := by
  obtain ⟨safe,valid,stk,present⟩ := ok.2.2 i
  refine kept _ _ safe ⟨valid,stk,?_⟩
  unfold value
  cases eq : lookup (offset (slot a.outer i)) 8 ys with
  | none => rw [eq] at present; contradiction
  | some _ => rfl

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.Slot.save
  M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf
  from M0.Certificates.Family.Queries.SkipReturn.Memory

private theorem written (done : FindTail.Result s u a.cursor a.out stop limit) :
    Keeps s.cells u.cells a.stack a.cursor a.out := by
  intro p v safe h
  rw [done.cells]
  exact ((h.save safe.2.2.1).save safe.2.2.1).put _ safe.2.2.2

private def code := rv_sites% KA.snapshot [resume,rv_pc% KA.chosen [24]]

private theorem test {r : Regs} (h : r.get 2 = .lit ((a.outer+80)+336))
    (eq : (a.outer+80)+336+8 = a.out+0) (zero : Slot ys (a.out+0) (.lit 0)) :
    Family.step mask d resume ⟨r,ys⟩ = some (failure,⟨r.set 10 (.lit 0),ys⟩) := by
  have loaded : fetch d ys .ld (.lit ((a.outer+80)+336+8)) = some (.lit 0) := by
    rw [eq]; exact zero.load
  change Family.sites mask d resume ⟨r,ys⟩ code = _
  unfold code
  rw [SkipEnter.load 10 2 8 (.lit 0) h loaded]
  rfl

theorem missing (ok : FrameOK a ys)
    (slots : Keeps ys s.cells a.stack a.cursor a.out)
    (stack : s.regs.get 2 = .lit ((a.stack+80)+336))
    (write : SkipTail.Writable d (a.out+0) 8)
    (done : FindTail.Result s u a.cursor a.out stop limit) :
    ∃ v, Family.run mask d FindTail.restore u 2 = some (failure,v) ∧ v.regs.get 10 = .lit 0 := by
  have kept := slots.trans (written done)
  have frame : u.regs.get 2 = .lit (a.outer+80) := by
    rw [done.stack,stack,SiteInfo.outer,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have pop : Family.step mask d FindTail.restore u =
      some (resume,⟨SkipReturn.Search.restored u.regs a.outer (value ys a.outer),u.cells⟩) :=
    restoreStep (ok.slotAt kept) frame ok.2.1 (by decide +kernel)
  have zero : Slot u.cells (a.out+0) (.lit 0) := by
    rw [done.cells]
    exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf write
  rw [Family.run,pop,Option.bind_some,Family.run,test (a:=a) (by rfl) ok.1 zero,
    Option.bind_some,Family.run]
  exact ⟨_,rfl,rfl⟩

end M0.Runtime.Reloc.Family.Queries.FindNext
