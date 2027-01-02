import M0.Certificates.Family.Queries.SkipFeature.Walk.Begin

/-! CStr::new searches for a NUL using the increasing-index variant of
the byte loop. Return to the actual linked PC with the child name slice. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open ByteScan (Loop)
open SkipEnter.Validate (branch)

private def index := rv_pc% KA.cstrNew [1]
private def first := rv_sites% KA.initSnapshot [KA.cstrNew,index]
private def setup := rv_sites% KA.initSnapshot [index,Loop.indexed.start]
private def leave := rv_sites% KA.initSnapshot [Loop.indexed.hit,rv_pc% KA.cstrNew [10]]

private theorem prepare (h : StartName f s j len) (positive : 0 < len) (small : len < 2^64) :
    Family.run mask d KA.cstrNew s 2 = some (Loop.indexed.start,
      Loop.indexed.frame .tree s (j+4) 0 len (s.regs.get 13)) := by
  cases s with
  | mk r cs =>
    have pre : Family.step mask d KA.cstrNew ⟨r,cs⟩ = some (index,⟨r,cs⟩) := by
      change Family.sites mask d KA.cstrNew ⟨r,cs⟩ first = _
      unfold first
      rw [branch .BEQ 11 0 22 (addr len) 0 (rv_pc% KA.cstrNew [8]) index h.count rfl]
      have nonzero : bcond .BEQ (addr len) 0 = false := by
        have ne : addr len ≠ 0 := by
          intro eq
          have size := SkipProperty.num small
          rw [eq] at size
          exact (Nat.ne_of_gt positive) size.symm
        simp [bcond]; exact ne
      rw [nonzero];rfl
    rw [Family.run,pre,Option.bind_some,Family.run]
    let a := r |>.set 12 (.lit (addr len)) |>.set 11 (.lit 0)
    have code : Family.step mask d index ⟨r,cs⟩ = some (Loop.indexed.start,⟨a,cs⟩) := by
      change Family.sites mask d index ⟨r,cs⟩ setup = _
      unfold setup
      rw [SkipEnter.move 12 11 (.lit (addr len)) h.count]
      rfl
    rw [code,Option.bind_some,Family.run]
    change some (_,Model.mk a cs) = some (_,Model.mk
      ((a.set 10 (.ptr (addr (j+4)-0#64))).set 13 (r.get 13)) cs)
    rw [BitVec.sub_zero,SkipProperty.clearSet (show a.get 10 = .ptr (addr (j+4)) from h.text),
      SkipProperty.clearSet (show a.get 13 = r.get 13 from rfl)]

private theorem ret (ra : r.get 1 = .lit scanned) :
    Family.step mask d Loop.indexed.hit ⟨r,cs⟩ = some (scanned,⟨r,cs⟩) := by
  change Family.sites mask d Loop.indexed.hit ⟨r,cs⟩ leave = _
  unfold leave
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d Loop.indexed.hit (rv_pc% KA.cstrNew [10]) ⟨r,cs⟩
    (.core (.jalr 0 1 0))).bind _ = _
  simp only [act,Regs.core,ra]
  rfl

theorem scan (h : StartName f s j len) (src : Source d dt)
    (name : SkipEnter.Name dt mask (j+4) len key) :
    ∃ n t, Family.run mask d KA.cstrNew s n = some (scanned,t) ∧ Named f t j len key.length := by
  have small := src.small
  have inside := name.within
  have width : len < 2^64 := by omega
  have found : ByteScan.search (ByteScan.Storage.tree.text d) Loop.indexed.test (j+4) len =
      .hit key.length 0 := by
    change ByteScan.search d.text Loop.property.test _ _ = _
    rw [src.text]
    exact ByteScan.search_cstr name.cstr
  have path := ByteScan.run (d := d) (h := mask) Loop.indexed .tree s (s.regs.get 13)
    (j:=j+4) (left:=len) (used:=0) (total:=len) (Nat.zero_add _)
    name.positive width (by rw [src.size]; exact small)
    (by change _ ≤ d.size;rw [src.size];exact inside) (by
      rw [found]
      intro k lo hi
      exact decide_eq_true (name.free k lo hi))
  dsimp only at path
  rw [found] at path
  simp only [ByteScan.Result.blocks,ByteScan.Loop.finish] at path
  let t := Loop.indexed.frame .tree s (j+4+key.length) (0+key.length) len (.lit 0)
  have out : Family.step mask d Loop.indexed.hit t = some (scanned,t) := ret h.ra
  refine ⟨2+(2*key.length+1)+1,t,?_,
    ⟨⟨⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,h.saved,h.pos⟩,h.whole,h.orig⟩,?_,?_⟩⟩
  · rw [run_split,run_split,prepare h name.positive width,Option.bind_some]
    dsimp only
    rw [path,Option.bind_some]
    change Family.run mask d Loop.indexed.hit t 1 = _
    rw [Family.run,out]; rfl
  · change Value.ptr (addr (j+4+key.length)-addr (0+key.length)) = _
    rw [Nat.zero_add,←plus,BitVec.add_sub_cancel]
  change Value.lit (addr (0+key.length)) = _
  rw [Nat.zero_add]

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
