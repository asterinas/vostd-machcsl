import M0.MappedLoop
import M0.EarlyBase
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
def loopPC : Addr := 0xffffffff802785d0
def exitPC : Addr := 0xffffffff802785e0

def beginRows : Switch.Code :=
  rv_code% KA.snapshot [KA.memcpy, KA.memcpy + 0x8,
    0xffffffff80278540, 0xffffffff80278556]

def alignRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff8027856c, 0xffffffff80278580,
    0xffffffff802785ca, 0xffffffff802785d0]

def loadRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802785d0, 0xffffffff802785d4]

def storeRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802785d4, 0xffffffff802785d8]

def advanceRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802785d8, 0xffffffff802785e0]

def loopRows := loadRows ++ storeRows ++ advanceRows

def exitRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802785e0, 0xffffffff802785e2,
    0xffffffff802786a0, 0xffffffff802786ac,
    0xffffffff802786bc, 0xffffffff802786c0]

def rows := beginRows ++ alignRows ++ loopRows ++ exitRows

theorem row_count : rows.length = 29 := by decide +kernel

end M0.Copy
