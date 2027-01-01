import M0.Certificates.Checks.ChildShape.Proof
import M0.Certificates.Family.Queries.SkipEnter.Properties.Args

/-! At iterator instruction 114 the node header has been returned in the
output buffer and the original stream position has been restored. The
subtree itself belongs to the recursive skip_current_node contract. -/
namespace M0.Runtime.Reloc.Family.Queries.Iterator
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)

set_option maxHeartbeats 4600000
set_option maxRecDepth 65536

def back := rv_pc% KA.fdtChild [115]
def restore := rv_pc% KA.fdtChild [74]
def stream (dt : File) (s : Child.Step) := Fdt.word dt 8 + s.pos
def limit (dt : File) := Fdt.word dt 8 + Fdt.word dt 36
def top (f : Child.Frame) := f.sp-64
def base (f : Child.Frame) := Stack.addr (top f)
def cursor (f : Child.Frame) := Stack.addr f.cursor
def sp (f : Child.Frame) := SkipReturn.lower (base f)
def data (img : Image) (dt : File) (f : Child.Frame) := raw dt (roBytes img) (Child.writable f)

/-- A saved word outside the two cursor slots, also above the recursive
frame. The natural-number offset is used by the iterator's return ABI. -/
def word (cs : Cells) (a : PAddr) (v : Value) : Prop :=
  legal a 8 Stack.localBank = true ∧ inStack a 8 = true ∧ lookup (offset a) 8 cs = some v

def kept (f : Child.Frame) (cs : Cells) (a : PAddr) (v : Value) : Prop :=
  offset (sp f+72)+8 ≤ offset a ∧ SkipReturn.Clear (sp f) (cursor f) a ∧ word cs a v

def field (f : Child.Frame) (cs : Cells) (n : Nat) (v : Value) : Prop :=
  offset (Stack.addr n) = n ∧ kept f cs (Stack.addr n) v

def slots (f : Child.Frame) (cs : Cells) : Prop :=
  kept f cs (base f+56) (.lit f.ret) ∧ kept f cs (base f+48) (.reg 8) ∧
  kept f cs (base f+40) (.reg 9) ∧ kept f cs (base f+32) (.reg 18) ∧
  kept f cs (base f+24) (.reg 19)

def output (dt : File) (f : Child.Frame) (s : Child.Step) (cs : Cells) : Prop :=
  field f cs f.out (.ptr (Ascii.idx (s.name dt))) ∧
  field f cs (f.out+8) (.lit (Ascii.idx s.length)) ∧
  field f cs (f.out+16) (.lit KA.deviceTree) ∧
  field f cs (f.out+24) (Child.ptr dt s.props) ∧
  field f cs (f.out+32) (Child.len dt s.props)

def call (dt : File) (f : Child.Frame) (s : Child.Step) (q : Model) : Prop :=
  q.regs.get 1 = .lit back ∧ q.regs.get 2 = .lit (sp f+80) ∧
  q.regs.get 10 = .lit (cursor f) ∧ q.regs.get 11 = .lit KA.deviceTree ∧
  word q.cells (cursor f+0) (.ptr (addr (stream dt s))) ∧
  word q.cells (cursor f+8) (.lit (addr (limit dt-stream dt s))) ∧
  slots f q.cells ∧ output dt f s q.cells ∧
  ∀ i : Reg, 20 ≤ i.toNat → i.toNat ≤ 27 → q.regs.get i = .reg i

def room (dt : File) (f : Child.Frame) (s : Child.Step) (stop depth : Nat) : Prop :=
  dt.size < 2^64 ∧ limit dt ≤ dt.size ∧ limit dt < 2^63 ∧
  stop+4 = Fdt.word dt 8 + s.stop ∧
  top f % 8 = 0 ∧ f.cursor % 8 = 0 ∧
  80*(depth+1)+192 ≤ top f ∧ top f+80 ≤ f.cursor ∧ f.cursor+16 ≤ Stack.size ∧
  offset (cursor f+0) = f.cursor ∧ offset (cursor f+8) = f.cursor+8 ∧
  sp f+80 = base f ∧ base f+64 = Stack.addr f.sp ∧ jumpPc f.ret = f.ret

local instance (cs : Cells) (a : PAddr) (v : Value) : Decidable (word cs a v) := by
  unfold word
  infer_instance

local instance (f : Child.Frame) (cs : Cells) (a : PAddr) (v : Value) :
    Decidable (kept f cs a v) := by
  unfold kept SkipReturn.Clear
  infer_instance

local instance (f : Child.Frame) (cs : Cells) (n : Nat) (v : Value) :
    Decidable (field f cs n v) := by
  unfold field
  infer_instance

local instance (f : Child.Frame) (cs : Cells) : Decidable (slots f cs) := by
  unfold slots
  infer_instance

local instance (dt : File) (f : Child.Frame) (s : Child.Step) (cs : Cells) :
    Decidable (output dt f s cs) := by
  unfold output
  infer_instance

instance (dt : File) (f : Child.Frame) (s : Child.Step) (q : Model) :
    Decidable (call dt f s q) := by
  unfold call
  infer_instance

instance (dt : File) (f : Child.Frame) (s : Child.Step) (stop depth : Nat) :
    Decidable (room dt f s stop depth) := by
  unfold room
  infer_instance

end M0.Runtime.Reloc.Family.Queries.Iterator
