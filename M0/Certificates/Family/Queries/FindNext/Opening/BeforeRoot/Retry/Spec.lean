import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Link

/-! The second /chosen lookup reuses the canonical split iterator and the
verified NOP scan. Only five slots of the previous caller's frame are live
at the root name. All other restored words must lie outside its write set. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
local instance retrySpecWindow : Stack.Window := .whole

namespace Retry

def scratch (a : SiteInfo) : Cells :=
  let base := sp a
  [⟨offset (base+80),8,.lit 1⟩,⟨offset (base+88),8,.lit 1⟩,
    ⟨offset (base+96),8,.lit (a.key.width+1)⟩,⟨offset (base+104),8,.lit (a.key.path-1)⟩,
    ⟨offset (base+152),2,.lit 1⟩]

def seed (a : SiteInfo) (r : Regs) : Model :=
  let r := ((r.set 2 (.lit (sp a))).set 8 (.lit a.out)).set 9 (.lit a.cursor)
  let r := ((r.set 10 (.lit (a.key.path-1))).set 11 (.lit 0)).set 18 (.lit KA.deviceTree)
  ⟨r,scratch a⟩

def protect (d : Data) (a : SiteInfo) : Nat → Bool := fun i =>
  d.writable i && (i < offset (sp a)+232 || (offset a.cursor ≤ i && i < offset a.cursor + 16))

def guarded (d : Data) (a : SiteInfo) := {d with writable := protect d a}

variable {dt : File} {j : Nat}
variable {a : SiteInfo} {s t : Model}

structure FrameAt (s : Model) (a : SiteInfo) : Prop where
  stack : s.regs.get 2 = .lit (sp a)
  out : s.regs.get 8 = .lit a.out
  cur : s.regs.get 9 = .lit a.cursor
  key : s.regs.get 10 = .lit (a.key.path-1)
  zero : s.regs.get 11 = .lit 0
  tree : s.regs.get 18 = .lit KA.deviceTree
  params : scratch a ⊆ s.cells

theorem FrameAt.pass (pre : FrameAt s a) (h : Stable (loaded s (Fdt.word dt 8) (Opening.limit dt)) t) :
    FrameAt t a := by
  have keep (i : Reg) (live : i ∈ [2,8,9,10,11,18]) : t.regs.get i = s.regs.get i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl|rfl|rfl|rfl <;> apply h.2 <;> decide
  refine ⟨(keep 2 (by decide)).trans pre.stack,(keep 8 (by decide)).trans pre.out,
    (keep 9 (by decide)).trans pre.cur,(keep 10 (by decide)).trans pre.key,
    (keep 11 (by decide)).trans pre.zero,(keep 18 (by decide)).trans pre.tree,?_⟩
  rw [h.1]
  exact pre.params

private theorem noChange {r : Regs} {i : Reg} {v : Value} (h : r.get i = v) (nz : i ≠ 0#5) :
    r.set i v = r := by
  funext k
  rw [Regs.set]
  split
  · subst k
    simpa only [Regs.get,nz,ite_false] using h.symm
  rfl

theorem FrameAt.normal (pre : FrameAt s a) (c : Current s (Fdt.word dt 8) j (Opening.limit dt)) :
    s.regs = (atName (seed a s.regs) s.regs (Fdt.word dt 8) j (Opening.limit dt)).regs := by
  have seedEq : (seed a s.regs).regs = s.regs := by
    simp only [seed,noChange pre.stack (by decide),noChange pre.out (by decide),
      noChange pre.cur (by decide),noChange pre.key (by decide),
      noChange pre.zero (by decide),noChange pre.tree (by decide)]
  let v := Model.mk s.regs (scratch a)
  have c' : Current v (Fdt.word dt 8) j (Opening.limit dt) :=
    ⟨c.total,c.left,c.pointer,c.consumed⟩
  have same : Stable (loaded (seed a s.regs) (Fdt.word dt 8) (Opening.limit dt)) v := by
    refine ⟨rfl,?_⟩
    intro i a b c12 d e f g h k l m
    by_cases test : i = 23
    · subst i; exact c.total
    simp only [v,loaded,Regs.get,Regs.set,seedEq,c12,test,ite_false]
  have eq := congrArg Model.regs (c'.eq same)
  exact eq

def frameCells (xs : Success.Shelf) (p : Pattern.Params) :=
  xs.map fun q => Cell.mk (offset q.address) 8
    (Substitution.value (Success.bind Regs.init Success.labels) (q.arg.eval p))

def covers (d : Data) (a : SiteInfo) (xs : Success.Shelf) (p : Pattern.Params) :=
  (frameCells xs p).all (fun c => Frame.separate (scratch a) c && Frame.outside (protect d a) c)

end Retry

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
