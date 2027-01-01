import M0.Certificates.Family.Queries.SkipFeature.Spec
import M0.Certificates.Family.Queries.SkipEnter.Properties.Decode

/-! Recover the property iterator call from its live arguments. The
result buffer, return PC, key length and padded payload length are
derived from the caller and file, with no supplied output snapshot. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Function (Result Tree)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536


open SkipEnter.Properties (Items)

structure Reader where
  top : Nat
  out : Nat
  ret : PAddr

def Reader.stack (a : Reader) := Stack.addr a.top
def Reader.abi (a : Reader) (c : Cut) : SkipProperty.ABI :=
  ⟨Stack.addr a.out,a.ret,c.model.regs.get 8,c.model.regs.get 9,c.model.regs.get 18,c.model.regs.get 19⟩

def Reader.region (a : Reader) : Region := ⟨a.top+16,a.out,32⟩

def Reader.space (a : Reader) : Prop :=
  a.top % 8 = 0 ∧ a.out % 8 = 0 ∧ 192 ≤ a.top ∧ a.top+16 ≤ a.out ∧
    a.out+40 ≤ Stack.size ∧ a.out+32 ≤ 0x3ee8

def Reader.call (a : Reader) (c : Cut) (limit j : Nat) : Prop :=
  c.pc = KA.nodeProperty ∧ c.model.regs.get 2 = .lit a.stack ∧
  c.model.regs.get 1 = .lit a.ret ∧ c.model.regs.get 3 = .reg 3 ∧
  c.model.regs.get 10 = .lit (Stack.addr a.out) ∧ c.model.regs.get 11 = .lit a.stack ∧
  c.model.regs.get 12 = .lit KA.deviceTree ∧
  Iterator.word c.cells (a.stack+0) (.ptr (addr j)) ∧
  Iterator.word c.cells (a.stack+8) (.lit (addr (limit-j))) ∧
  ∀ i : Reg, preserved i = true → plain (c.model.regs i) = true

instance (a : Reader) : Decidable a.space := by
  unfold Reader.space
  infer_instance

instance (a : Reader) (c : Cut) (limit j : Nat) : Decidable (a.call c limit j) := by
  unfold Reader.call Iterator.word
  infer_instance

def Reader.words (a : Reader) (dt : File) (limit j stop len : Nat) : Cells :=
  [⟨a.top,8,.ptr (addr stop)⟩,⟨a.top+8,8,.lit (addr (limit-stop))⟩,
    ⟨a.out,8,.ptr (addr (SkipProperty.start dt j))⟩,⟨a.out+8,8,.lit (addr len)⟩,
    ⟨a.out+16,8,.ptr (addr (j+12))⟩,⟨a.out+24,8,.lit (addr (SkipProperty.size dt j))⟩]

def Reader.target (a : Reader) (dt : File) (c : Cut) (limit j stop len : Nat) : Cut :=
  a.region.target c (jumpPc a.ret) (a.words dt limit j stop len)

def Reader.resume (a : Reader) (dt : File) (c : Cut) (limit j : Nat) : Option Cut := do
  guard (dt.size < 2^64 ∧ limit ≤ dt.size ∧ Fdt.word dt j = 3 ∧ a.space ∧ a.call c limit j)
  let (stop,len) ← Items.take dt (scanMask dt) limit j
  return a.target dt c limit j stop len

def property (dt : File) (c : Cut) : Option Cut := do
  let .lit sp := c.model.regs.get 2 | none
  let .lit out := c.model.regs.get 10 | none
  let .lit ra := c.model.regs.get 1 | none
  let a := Reader.mk (offset sp) (offset out) ra
  let some (.ptr pos) := Reloc.lookup a.top 8 c.cells | none
  let some (.lit len) := Reloc.lookup (a.top+8) 8 c.cells | none
  a.resume dt c (pos.toNat+len.toNat) pos.toNat

end M0.Runtime.Reloc.Family.Queries.SkipFeature
