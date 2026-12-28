import M0.Boot.Relocate
import MachCSL.Tactic.Relocate
import M0.Runtime.Early.EarlyBase
import MachCSL.WpSmodeTail
import MachCSL.WpMappedMem64

/-! The ELF's memcpy thunk and the aligned, whole-doubleword path of
compiler_builtins::mem::memcpy. This is the large-copy path used when
publishing EarlyBootInfo. -/

namespace M0.Copy
open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def entry : Addr := KA.memcpy
def loopPC : Addr := KA.memcpyImpl + 0x90
def exitPC : Addr := KA.memcpyImpl + 0xa0

/-- The veneer and the implementation can be placed independently.
Use the actual U and I immediates of the linked AUIPC/JALR pair. -/
def upper : BitVec 20 :=
  (rv_row% KA.snapshot [KA.memcpy] : Row).word.extractLsb' 12 20
def lower : BitVec 12 :=
  (rv_row% KA.snapshot [KA.memcpy + 4] : Row).word.extractLsb' 20 12

def scratch (l : KernelLayout) : Addr :=
  l.memcpy + BitVec.signExtend 64 (upper ++ 0#12)

structure Placement (l : KernelLayout) : Prop where
  veneer : Mapped.CodeRange l.memcpy 8
  body : Mapped.CodeRange l.memcpyImpl 0x182
  target : jumpPc (scratch l + BitVec.signExtend 64 lower) = l.memcpyImpl

theorem here : Placement KA.linked :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def beginAt (l : KernelLayout) : Switch.Code :=
  (rv_reloc% KA.snapshot (KA.memcpy => l.memcpy) [0, 8]) ++
  (rv_reloc% KA.snapshot (KA.memcpyImpl => l.memcpyImpl) [0, 0x16])

def alignAt (l : KernelLayout) : Switch.Code :=
  rv_reloc% KA.snapshot (KA.memcpyImpl => l.memcpyImpl) [0x2c, 0x40, 0x8a, 0x90]

def loadAt (l : KernelLayout) : Switch.Code :=
  rv_reloc% KA.snapshot (KA.memcpyImpl => l.memcpyImpl) [0x90, 0x94]

def storeAt (l : KernelLayout) : Switch.Code :=
  rv_reloc% KA.snapshot (KA.memcpyImpl => l.memcpyImpl) [0x94, 0x98]

def advanceAt (l : KernelLayout) : Switch.Code :=
  rv_reloc% KA.snapshot (KA.memcpyImpl => l.memcpyImpl) [0x98, 0xa0]

def loopAt (l : KernelLayout) := loadAt l ++ storeAt l ++ advanceAt l

def exitAt (l : KernelLayout) : Switch.Code :=
  rv_reloc% KA.snapshot (KA.memcpyImpl => l.memcpyImpl)
    [0xa0, 0xa2, 0x160, 0x16c, 0x17c, 0x180]

def rowsAt (l : KernelLayout) := beginAt l ++ alignAt l ++ loopAt l ++ exitAt l

def rows := rowsAt KA.linked

theorem row_count : rows.length = 29 := by decide +kernel

end M0.Copy
