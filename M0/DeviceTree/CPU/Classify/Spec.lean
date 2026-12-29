import M0.DeviceTree.CPU.Result
import M0.DeviceTree.Parser.Key
import M0.Runtime.Allocation.CountTag

/-! Classify a CPU child using the bytes of its name. The aligned
slice supplies at most seven preceding bytes for the memchr alignment.
The classifier may only read the name length from the stack. -/
namespace M0.Runtime.Reloc.Classify
open MachCSL LeanRV64D M0.Early Allocation.Processors

def base (pos : Nat) := pos - pos % 8
def span (pos len : Nat) := pos % 8 + len

def data (img : Image) (dt : File) (pos len : Nat) : Data :=
  ⟨fun j => if j < span pos len then Dtb.byte dt (base pos+j) else 0,
    span pos len,roBytes img,fun _ => false,fun _ _ => none⟩

def regs (pos : Nat) : Regs :=
  let r := ((Regs.init.set 2 (.lit sp)).set 9 (.lit key)).set 20 (.ptr (Ascii.idx (pos%8)))
  ((r.set 23 (.lit 15)).set 24 (.lit 64)).set 25 (.lit 3)

def initial (pos len : Nat) : Model :=
  ⟨regs pos,[⟨0x3e08,8,.lit (Ascii.idx len)⟩]⟩

def dest (cpu : Bool) := if cpu then Name.buildPC else nextPC

def saved (pos len : Nat) (r : Regs) : Prop :=
  r.get 2 = .lit sp ∧ r.get 3 = .reg 3 ∧ r.get 8 = .reg 8 ∧
  r.get 9 = .lit key ∧ r.get 18 = .reg 18 ∧ r.get 20 = .ptr (Ascii.idx (pos%8)) ∧
  r.get 21 = .reg 21 ∧ r.get 22 = .reg 22 ∧ r.get 23 = .lit 15 ∧
  r.get 24 = .lit 64 ∧ r.get 25 = .lit 3 ∧ r.get 27 = .lit (Ascii.idx len)

instance (pos len : Nat) (r : Regs) : Decidable (saved pos len r) := by
  unfold saved
  infer_instance

/-- Stop at the split between packing a CPU descriptor and moving on
to the next child. Running out of fuel rejects the proposal. -/
def seek (d : Data) (stop : PAddr) (pc : PAddr) (s : Model) : Nat → Option Model
  | 0 => none
  | n+1 => if pc == stop then some s else
      (step program d pc s).bind fun q => seek d stop q.1 q.2 n

def check (img : Image) (dt : File) (pos len : Nat) (cpu : Bool) : Bool :=
  pos + len ≤ dt.size &&
    (seek (data img dt pos len) (dest cpu) nodePC (initial pos len) (64+4*len)).any
      fun s => decide (saved pos len s.regs)

end M0.Runtime.Reloc.Classify
