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
  ⟨digitsPC, KA.roStart + 0x4b80, KA.roStart + 0x9c63, KA.fmtWrite - 0x998⟩
def hexBuffer : Buffer := ⟨hexSP,initStackPA,initStackSize,0x3c78⟩

def digitBytes : Binary.Snapshot :=
  [⟨digitsPC.toNat,64,0x330080e7ffffe0978542bbb50613468945850000c517010507138d1d0028f57515fd078500d580230006c68396b2811100f57693b02606130171059300007617⟩]

def hexCode : LowerHex.Code where
  setup := rv_sites% digitBytes [digitsPC,digitsPC+12]
  loop := rv_sites% digitBytes [digitsPC+12,digitsPC+34]
  call := rv_sites% digitBytes [digitsPC+34,digitsPC+64]
  lut := ⟨7,0xb02⟩
  text := ⟨12,0xbbb⟩
  callee := ⟨0xffffe,0x330⟩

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
