import M0.Certificates.Family.Queries.SkipProperty.Spec
import M0.DeviceTree.Arguments.Arguments

/-! The published Fdt descriptor supplies exactly the four reads of str_at_offset. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipProperty
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Frame Writable storeStep saved)
open SkipReturn (Slot assign)
open SkipEnter (Position)
open SkipEnter.Properties (Input Live Protected resume Parse)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

private theorem extendWord (dt : File) (j : Nat) :
    (BitVec.ofNat 32 (Fdt.word dt j)).setWidth 64 = addr (Fdt.word dt j) := by
  rw [←Node.Property.Four.word]
  have := (Node.Property.Four.bytes dt j).value.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt this,
    addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- The descriptor lies above the read-only bank for any selected stack window. -/
private theorem extra [w : Stack.Window] {op : Load} {d : Data} {cs : Cells} {a : PAddr}
    (after : initRoPA.toNat + initRoSize < (physical a).toNat + op.width) :
    fetch d cs op (.lit a) = d.extra a op := by
  rw [fetch,ite_eq_right]
  intro h
  have upper := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).2
  rw [(@Stack.bounds w).2.2.2.2.2.2] at upper
  exact Nat.not_lt.mpr upper after

theorem argsDescriptor [Stack.Window] (img : Image) (dt : File) : Descriptor (Reloc.Args.data img dt) dt := by
  constructor
  · intro cs; rw [extra (by decide +kernel)]; kernel_rfl
  · intro cs; rw [extra (by decide +kernel)]; kernel_rfl
  · intro cs; rw [extra (by decide +kernel),←extendWord]; kernel_rfl
  · intro cs; rw [extra (by decide +kernel),←extendWord]; kernel_rfl

end M0.Runtime.Reloc.Family.Queries.SkipProperty
