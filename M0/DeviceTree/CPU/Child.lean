import M0.Runtime.Reloc.Record

/-! Symbolic execution of the compiled FdtNode::children iterator.
The caller selects the stack layout and labels. Constants in the answer
are checked at the actual return PC, after recursive subtree skipping. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Child

structure Frame where
  sp : Nat
  cursor : Nat
  out : Nat
  ret : PAddr

structure Step where
  parent : Nat
  pos : Nat
  stop : Nat
  length : Nat
  blocks : Nat

def Step.name (s : Step) (dt : File) := Fdt.word dt 8 + s.pos + 4
def Step.props (s : Step) := s.pos + 4 + Fdt.align4 (s.length+1)

def writable (f : Frame) (j : Nat) : Bool :=
  j < f.sp || (f.cursor ≤ j && j < f.cursor+16) || (f.out ≤ j && j < f.out+56)

def regs (f : Frame) :=
  (((Regs.init.set 1 (.lit f.ret)).set 2 (.lit (Stack.addr f.sp))).set 10
    (.lit (Stack.addr f.out))).set 11 (.lit (Stack.addr f.cursor))

def ptr (dt : File) (j : Nat) : Value := .ptr (Ascii.idx (Fdt.word dt 8 + j))
def len (dt : File) (j : Nat) : Value := .lit (Node.Property.available dt j)

def start (f : Frame) (s : Step) (dt : File) : Model :=
  ⟨regs f,[⟨f.cursor,8,ptr dt s.pos⟩,⟨f.cursor+8,8,len dt s.pos⟩,⟨f.cursor+72,1,.lit 0⟩,
    ⟨f.cursor+32,8,.lit KA.deviceTree⟩,⟨f.cursor+40,8,ptr dt s.parent⟩,
    ⟨f.cursor+48,8,len dt s.parent⟩]⟩

def Saved (r : Regs) : Prop :=
  r.get 3 = .reg 3 ∧ r.get 4 = .reg 4 ∧ r.get 8 = .reg 8 ∧
  r.get 9 = .reg 9 ∧ r.get 18 = .reg 18 ∧
  ∀ d : Reg, 19 ≤ d.toNat → d.toNat ≤ 27 → r.get d = .reg d

def Answer (f : Frame) (s : Step) (dt : File) (t : Model) : Prop :=
  t.regs.get 1 = .lit f.ret ∧ t.regs.get 2 = .lit (Stack.addr f.sp) ∧ Saved t.regs ∧
  lookup f.cursor 8 t.cells = some (ptr dt s.stop) ∧
  lookup (f.cursor+8) 8 t.cells = some (len dt s.stop) ∧
  lookup f.out 8 t.cells = some (.ptr (Ascii.idx (s.name dt))) ∧
  lookup (f.out+8) 8 t.cells = some (.lit (Ascii.idx s.length)) ∧
  lookup (f.out+16) 8 t.cells = some (.lit KA.deviceTree) ∧
  lookup (f.out+24) 8 t.cells = some (ptr dt s.props) ∧
  lookup (f.out+32) 8 t.cells = some (len dt s.props)

instance (f : Frame) (s : Step) (dt : File) (t : Model) : Decidable (Answer f s dt t) := by
  unfold Answer Saved
  infer_instance

def check (img : Image) (dt : File) (f : Frame) (s : Step) : Bool :=
  match run program (raw dt (roBytes img) (writable f)) KA.fdtChild (start f s dt) s.blocks with
  | none => false
  | some (pf,t) => pf == f.ret && decide (Answer f s dt t)

def counting (first : Bool) : Frame :=
  ⟨0x3d20,0x3db0,0x3e00,KA.processorCount + (if first then 0x6c else 0xac)⟩

end Child

end M0.Runtime.Reloc
