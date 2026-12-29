import M0.Memory.Copy
import M0.Runtime.Early.EarlyDecode
import M0.Boot.PostFdt.PostFdtCopy

/-! Final field stores, publication and return from the two nested
EarlyBootInfo initializers. The successful parse path returns to the
first instruction below. -/

namespace M0.Publish
open MachCSL LeanRV64D M0.Bare M0.Early

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def start : Addr := (rv_pc% KA.infoSlow [104])
def popPC : Addr := (rv_pc% KA.infoSlow [124])
def caller : Addr := (rv_pc% KA.riscv_boot [123])
def outerPA : Addr := (KA.stackTop - 0x90)
def stack : Addr := (KA.sp - 0x3190)
def flag : Addr := (KA.earlyInfo + 0x3070)

def prepare : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.infoSlow [104]), (rv_pc% KA.infoSlow [121])]

def release : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.infoSlow [121]), (rv_pc% KA.infoSlow [124])]

def pop : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.infoSlow [124]), (rv_pc% KA.infoSlow [139]),
    (rv_pc% KA.infoOnce [14]), KA.infoSlow]

def rows := code prepare ++ Copy.rows ++ code release ++ pop

theorem count : rows.length = 69 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Publish
