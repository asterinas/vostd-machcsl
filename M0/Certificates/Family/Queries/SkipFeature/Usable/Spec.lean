import M0.Certificates.Family.Queries.SkipFeature.Batch
import M0.DeviceTree.Format.Children

/-! Recover the source CPU node from the iterator passed to usableHarts.
The abstract result is Fdt.usableHart for that very node. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open SkipTail (addr)
open Fdt.Format (Token Head)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- The token reader accepts arbitrary property order and NOP padding.
Stop before any nested controller or the closing token. -/
def fields (dt : File) (hdr : Fdt.Header) : Nat → Nat → Option (List Token)
  | 0,_ => none
  | n+1,j => do
    match ← Fdt.Format.read dt hdr j with
    | .more (.property key field) after =>
      return ⟨j,.property key field⟩ :: (← fields dt hdr n after)
    | .more .nop after => fields dt hdr n after
    | .more (.enter _) _ | .more .leave _ => return []
    | .last => none

structure Call where
  cpu : PAddr
  ret : PAddr
  name : Nat
  size : Nat
  pos : Nat

def Call.node (a : Call) (dt : File) : Option Fdt.Node := do
  let h ← Fdt.header dt
  let some (.more (.enter key) after) := Fdt.Format.read dt h (a.name-4) | none
  guard (h.start+4 ≤ a.name ∧ key.length = a.size ∧ after = a.pos)
  let ts ← fields dt h ((h.stop-a.pos)/4) a.pos
  return Fdt.Format.Library.enter key ts

def Call.entry (a : Call) (dt : File) (c : Cut) : Prop :=
  c.pc = KA.usableHarts ∧ c.model.regs.get 1 = .lit a.ret ∧
    c.model.regs.get 10 = .lit a.cpu ∧ c.model.regs.get 3 = .reg 3 ∧
    Iterator.word c.cells (a.cpu+56) (.ptr (addr a.name)) ∧
    Iterator.word c.cells (a.cpu+64) (.lit (addr a.size)) ∧
    Iterator.word c.cells (a.cpu+72) (.lit KA.deviceTree) ∧
    Iterator.word c.cells (a.cpu+80) (.ptr (addr a.pos)) ∧
    Iterator.word c.cells (a.cpu+88) (.lit (addr (Iterator.limit dt-a.pos))) ∧
    ∀ i : Reg, preserved i = true → plain (c.model.regs i) = true

def accepted (dt : File) (node : Fdt.Node) : PAddr :=
  if (Fdt.usableHart dt node).isSome then 1 else 0

def Call.post (a : Call) (dt : File) (node : Fdt.Node) (c t : Cut) : Prop :=
  t.pc = jumpPc a.ret ∧ t.model.regs.get 10 = .lit (accepted dt node) ∧
    t.model.regs.get 3 = .reg 3 ∧
    ∀ i : Reg, preserved i = true → t.model.regs i = c.model.regs i

instance (a : Call) (dt : File) (c : Cut) : Decidable (a.entry dt c) := by
  unfold Call.entry Iterator.word
  infer_instance

instance (a : Call) (dt : File) (node : Fdt.Node) (c t : Cut) :
    Decidable (a.post dt node c t) := by
  unfold Call.post
  haveI : ∀ i : Reg, Decidable (preserved i = true → t.model.regs i = c.model.regs i) :=
    fun i => by infer_instance
  haveI : Decidable (∀ i : Reg, preserved i = true → t.model.regs i = c.model.regs i) :=
    by infer_instance
  infer_instance

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
