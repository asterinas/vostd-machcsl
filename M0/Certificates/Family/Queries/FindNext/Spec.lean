import M0.Certificates.Family.Queries.FindNext.Extension
import M0.Certificates.Family.Queries.SkipEnter.Function.Read

/-! The continuation between sibling subtrees needs only the restored path arguments and the shared stream. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable storeStep)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t u v : Model} {xs ys zs : Cells} {sp cur out p pc pf npc a : PAddr} {r : Regs}
  {j k len stop limit n m : Nat} {key : Fdt.Name} {x y z : Value}

open SkipReturn.Search (Context Parent value)
open SkipEnter.Function (callerOf)

/-- The argument reader compares the next name against a path component
in the read-only image. Both its address and its length come from the
saved parent search registers. -/
structure Key where
  path : PAddr
  width : PAddr

def chosen : Key := ⟨Find.keyVA+1,6⟩

structure Searching (xs : Cells) (sp : PAddr) (key : Key) : Prop where
  device : value xs sp 3 = .lit KA.deviceTree
  path : value xs sp 7 = .lit key.path
  width : value xs sp 9 = .lit key.width

/-- The frame about to be popped, including the information needed to
restart search after a miss. -/
structure Pending (d : Data) (xs : Cells) (sp cur out : PAddr) (c : SkipReturn.Caller)
    (key : Key) : Prop extends Context d xs sp cur out c, Searching xs sp key

/-- Live values after the previous miss and the next BEGIN_NODE test.
The two dynamic flags passed in a5 and a6 are copied but unconstrained. -/
structure Ready (s : Model) (sp cur out : PAddr) (key : Key) (j limit : Nat) : Prop where
  stack : s.regs.get 2 = .lit ((sp+80)+336)
  result : s.regs.get 8 = .lit out
  cursor : s.regs.get 9 = .lit cur
  device : s.regs.get 18 = .lit KA.deviceTree
  count : s.regs.get 20 = .lit 4
  child : s.regs.get 21 = .lit 0x01000000
  path : s.regs.get 22 = .lit key.path
  width : s.regs.get 24 = .lit key.width
  pos : SkipEnter.Position s.cells cur j (limit-j)

/-- Exactly the linked caller ABI and the stream. All other initial
registers are free variables. The stack has no prologue, previous
subtree, spill area or stale miss cells in this model. -/
def seed (sp cur out : PAddr) (key : Key) (j limit : Nat) : Model :=
  let r := Regs.init |>.set 2 (.lit ((sp+80)+336)) |>.set 8 (.lit out) |>.set 9 (.lit cur)
    |>.set 18 (.lit KA.deviceTree) |>.set 20 (.lit 4) |>.set 21 (.lit 0x01000000)
    |>.set 22 (.lit key.path) |>.set 24 (.lit key.width)
  ⟨r,[⟨offset (cur+0),8,.ptr (addr j)⟩,⟨offset (cur+8),8,.lit (addr (limit-j))⟩]⟩

structure Called (d : Data) (s : Model) (sp cur out : PAddr) (key : Key) (j limit : Nat) : Prop where
  entry : SkipEnter.Function.Input s sp cur FindTail.miss j limit
  device : s.regs.get 11 = .lit KA.deviceTree
  pending : Pending d s.cells sp cur out (callerOf s FindTail.miss) key

variable {target : Key} {c : SkipReturn.Caller}

theorem ready (par : Parent s xs sp cur out) (saved : Searching xs sp target)
    (pos : SkipEnter.Position s.cells cur j (limit-j)) : Ready s sp cur out target j limit :=
  ⟨par.stack,par.result,par.cursor,par.device.trans saved.device,par.count,par.child,
    par.path.trans saved.path,par.width.trans saved.width,pos⟩

theorem Ready.refine (h : Ready s sp cur out target j limit) (sep : Separate s.cells) :
    Extends (Substitution.model s.regs (seed sp cur out target j limit)) s := by
  refine ⟨?_,?_,sep⟩
  · simp only [Substitution.model,seed,Substitution.set,Substitution.value]
    rw [show Substitution.regs s.regs Regs.init = s.regs by rfl,
      SkipProperty.clearSet h.stack,SkipProperty.clearSet h.result,SkipProperty.clearSet h.cursor,
      SkipProperty.clearSet h.device,SkipProperty.clearSet h.count,SkipProperty.clearSet h.child,
      SkipProperty.clearSet h.path,SkipProperty.clearSet h.width]
  intro c mem
  simp only [Substitution.model,seed,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact member h.pos.ptr.known
  exact member h.pos.left.known

end M0.Runtime.Reloc.Family.Queries.FindNext
