import M0.Code.Advance
import M0.Layout.DecodedAddress
import M0.Layout.PcRel
import M0.Runtime.LowerHex.Proof
import M0.Runtime.Format.Hex

/-! Static link for the M0 call. Only this layer knows the selected
image, scratch slot and PC-relative immediates. The actual ELF bytes
are discharged in Verification.M0.Format.Info. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped Iris
open M0.Runtime.LowerHex

set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

def hexLayout : Layout :=
  ⟨digitsPC, rv_addr% KA.formatSnapshot [digitsPC,rv_next% digitsPC [2]],
    rv_addr% KA.formatSnapshot [rv_next% digitsPC [14],rv_next% digitsPC [17]], KA.fmtIntegral⟩
def hexBuffer : Buffer := ⟨hexSP,initStackPA,initStackSize,0x3c78⟩

def relative (pc dst : PAddr) : LowerHex.Ref := ⟨PcRel.hi20 pc dst, PcRel.lo12 pc dst⟩

def hexCode : LowerHex.Code where
  setup := rv_sites% KA.formatSnapshot [digitsPC,rv_next% digitsPC [3]]
  loop := rv_sites% KA.formatSnapshot [rv_next% digitsPC [3],rv_next% digitsPC [11]]
  call := rv_sites% KA.formatSnapshot [rv_next% digitsPC [11],rv_next% digitsPC [21]]
  lut := relative digitsPC hexLayout.table
  text := relative (rv_next% digitsPC [14]) hexLayout.prefixAddr
  callee := relative (rv_next% digitsPC [19]) hexLayout.pad

theorem hexLinked : LowerHex.Linked hexLayout hexCode := by
  constructor <;> kernel_rfl

def HexBytes (img : Image) : Prop :=
  (∀ i : Fin 16, Literal img (hexLayout.table + BitVec.ofNat 64 i.val) 1 (ascii i.val)) ∧
  Literal img hexLayout.prefixAddr 2 0x7830

theorem hexBufferValid : BufferValid hexBuffer Allocation.imageBank :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem hexValidAt {sp : PAddr} {top : Nat} {m : Memory} {xs : Bytes} {img : Image}
    (buf : BufferValid ⟨sp,initStackPA,initStackSize,top⟩ Allocation.imageBank)
    (data : HexBytes img) (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    Valid hexLayout ⟨sp,initStackPA,initStackSize,top⟩ Allocation.imageBank m := by
  refine ⟨buf,?_⟩
  have ok : ∀ i : Fin 16, legal (hexLayout.table + BitVec.ofNat 64 i.val) 1
      Allocation.imageBank = true := by decide +kernel
  exact fun i => ⟨ok i,fun ys => (data.1 i).word (ReadOnly.newStack ro ys)⟩

theorem hexValid {m : Memory} {xs : Bytes} {img : Image}
    (data : HexBytes img) (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    Valid hexLayout hexBuffer Allocation.imageBank m :=
  hexValidAt hexBufferValid data ro

theorem hexInput (b : BootConfig) (r : RegMap) (v : PAddr) :
    LowerHex.Input hexBuffer (digitsRegs b r v) (FrameMeta.trackedStart b) := by
  constructor <;> kernel_rfl

theorem hexLengths : hexCode.setup.length = 3 ∧ hexCode.loop.length = 8 ∧
    hexCode.call.length = 10 := by decide +kernel

end M0.Runtime.Format.Console
