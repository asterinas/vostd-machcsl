import M0.Certificates.Family.Queries.FindNext.Opening
import M0.Certificates.Family.Queries.SkipEnter.Properties.Link

/-! `find_node` skips a contiguous list of root properties before checking
for a child. Its stream cursor belongs to the caller. The output of
`NodeProperty::parse` lies in the local 336-byte frame. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipProperty (ABI)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {j k limit stop len : Nat}

def test := rv_pc% KA.nodeFind [310]
def call := rv_pc% KA.nodeFind [322]
def back := rv_pc% KA.nodeFind [327]
def child := rv_pc% KA.nodeFind [330]
def guardChild := rv_pc% KA.nodeFind [332]

def sp (a : SiteInfo) := (a.stack+80)+336

def abi (a : SiteInfo) (parent : Value) : ABI :=
  ⟨sp a+160,back,.lit a.out,.lit a.cursor,.lit KA.deviceTree,parent⟩

/-- The caller frame is independent of the number and sizes of the
properties and can be checked once per ELF call site. -/
structure Space (d : Data) (a : SiteInfo) : Prop where
  area : ∀ parent, SkipProperty.Area d (sp a) a.cursor (abi a parent)
  buffer : SkipEnter.Validate.Buffer d (SkipProperty.str (sp a))
    (SkipProperty.str (sp a)) (SkipProperty.str (sp a)+24)

structure Live (s : Model) (a : SiteInfo) : Prop where
  stack : s.regs.get 2 = .lit (sp a)
  result : s.regs.get 8 = .lit a.out
  cursor : s.regs.get 9 = .lit a.cursor
  device : s.regs.get 18 = .lit KA.deviceTree
  prop : s.regs.get 20 = .lit 0x03000000
  bound : s.regs.get 21 = .lit 3
  path : s.regs.get 22 = .lit a.key.path
  width : s.regs.get 24 = .lit a.key.width

/-- Preserve the root's own property slice for subsequent inherited
cell lookups, in addition to the saved caller words above the result. -/
structure Kept (s t : Model) (a : SiteInfo) : Prop where
  parent : parentSlice t.regs = parentSlice s.regs
  slots : SkipProperty.Safe s.cells t.cells (sp a) a.cursor (abi a (s.regs.get 19))

theorem Kept.trans {u : Model} (left : Kept s t a) (right : Kept t u a) :
    Kept s u a :=
  ⟨right.parent.trans left.parent,fun x v hi clear old =>
    right.slots x v hi clear (left.slots x v hi clear old)⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
