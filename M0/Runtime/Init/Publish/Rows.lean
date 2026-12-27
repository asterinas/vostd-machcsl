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

def start : Addr := (KA.infoSlow + 0x148)
def popPC : Addr := (KA.infoSlow + 0x18a)
def caller : Addr := (KA.riscv_boot + 0x182)
def outerPA : Addr := (KA.stackTop - 0x90)
def stack : Addr := (KA.sp - 0x3190)
def flag : Addr := (KA.earlyInfo + 0x3070)

def prepare : List Site :=
  rv_sites% KA.snapshot [KA.infoSlow + 0x148, KA.infoSlow + 0x180]

def release : List Site :=
  rv_sites% KA.snapshot [KA.infoSlow + 0x180, KA.infoSlow + 0x18a]

def pop : Switch.Code :=
  rv_code% KA.snapshot [KA.infoSlow + 0x18a, KA.infoSlow + 0x1aa,
    KA.infoOnce + 0x26, KA.infoSlow]

def rows := code prepare ++ Copy.rows ++ code release ++ pop

theorem count : rows.length = 69 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Publish
