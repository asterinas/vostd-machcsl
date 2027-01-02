import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Static
import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Anchor
import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Empty

/-! Trace the cursor stores, the nonempty-buffer guard, and the empty
root name. The scan reads exactly the first (terminating) byte. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
local instance active : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {r : Regs} {j : Nat}

structure Input where
  img : Image
  dt : File
  mask : Mask
  r : Regs
  j : Nat

namespace Input
variable (x : Input)

def data := Reloc.Args.data x.img x.dt
def entry := initial x.dt x.r x.j
def start := Fdt.word x.dt 8
def limit := Opening.limit x.dt
def total := addr (x.limit-x.start)
def used := addr (x.j-x.start)
def left := x.total - x.used + (-4)
def body := (x.total - 4 - x.used) + (-4)

def probeName := rv_pc% KA.nodeFind [75]

private def untilRead := rv_sites% KA.snapshot [beginName,rv_pc% KA.nodeFind [74]]

def beforeRead := ((Static.sites x.mask x.data beginName x.entry untilRead).getD
  (beginName,x.entry)).2

theorem move :
    Static.step x.mask x.data beginName x.entry =
      some ((if bcond .BEQ (x.total + (-4)) x.used then rv_pc% KA.nodeFind [84] else probeName),
        x.beforeRead) := by kernel_rfl

def beforeByte := ((Static.step x.mask x.data probeName x.beforeRead).getD
  (beginName,x.entry)).2

theorem loadPtr :
    Static.step x.mask x.data probeName x.beforeRead = some (readName,x.beforeByte) ∧
      x.beforeByte.regs.get 14 = .ptr (addr x.j+4) := by
  constructor
  · kernel_rfl
  rw [←BitVec.zero_add (addr x.j + 4)]
  kernel_rfl

structure Valid : Prop where
  lower : x.start ≤ x.j
  room : x.j+12 ≤ x.limit
  inside : x.limit ≤ x.dt.size
  small : x.dt.size < 2^32
  name : SkipReturn.Label x.dt x.mask x.j x.limit []

variable {x}

theorem Valid.length (h : x.Valid) : x.left = addr (x.limit-x.j-4) := by
  have := h.room
  rw [left,total,used,BitVec.sub_eq_add_neg,adjusted h.lower (by omega),minus (by omega)]

theorem Valid.more (h : x.Valid) : bcond .BEQ (x.total + (-4)) x.used = false := by
  have a := h.lower
  have b := h.room
  have c := h.inside
  have d := h.small
  rw [total,used,minus (by omega),bcond]
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have hn := congrArg BitVec.toNat eq
  simp only [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x.limit-x.start-4 < 2^64),
    Nat.mod_eq_of_lt (by omega : x.j-x.start < 2^64)] at hn
  omega

def validated (x : Input) : Model := ⟨x.beforeByte.regs.set 15 (.lit 0),x.beforeByte.cells⟩

theorem thenRun {mask : Mask} {d : Data} {a b c : PAddr} {s t u : Model} {n m : Nat}
    (l : Family.run mask d a s n = some (b,t)) (r : Family.run mask d b t m = some (c,u)) :
    Family.run mask d a s (n+m) = some (c,u) := by
  rw [run_split,l,Option.bind_some]
  exact r

theorem single {mask : Mask} {d : Data} {a b : PAddr} {s t : Model}
    (h : Family.step mask d a s = some (b,t)) : Family.run mask d a s 1 = some (b,t) := by
  rw [Family.run,h,Option.bind_some,Family.run]

theorem Valid.read (h : x.Valid) :
    Family.run x.mask x.data beginName x.entry 3 = some (saveName,x.validated) := by
  have a := h.room
  have b := h.inside
  have c := h.small
  have src : Source x.data x.dt := ⟨rfl,rfl,by omega⟩
  have one := x.move
  have two := x.loadPtr.1
  rw [Static.step_eq,h.more] at one
  rw [Static.step_eq] at two
  have three := empty src h.name (by omega) x.loadPtr.2
  have first : Family.step x.mask x.data beginName x.entry = some (probeName,x.beforeRead) := one
  exact thenRun (single first) (thenRun (single two) (single three))

end Input

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
