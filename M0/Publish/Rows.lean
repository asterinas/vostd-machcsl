import M0.Copy
import M0.EarlyDecode
import M0.PostFdtCopy

/-! Final field stores, publication and return from the two nested
EarlyBootInfo initializers. The successful parse path returns to the
first instruction below. -/

namespace M0.Publish
open MachCSL LeanRV64D M0.Bare M0.Early

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def start : Addr := 0xffffffff80258cd4
def popPC : Addr := 0xffffffff80258d16
def caller : Addr := 0xffffffff80260760
def outerPA : Addr := 0x80244f70
def stack : Addr := 0xffffffff80241e70
def flag : Addr := 0xffffffff8028f5b0

def prepare : List Site :=
  rv_sites% KA.snapshot [0xffffffff80258cd4, 0xffffffff80258d0c]

def release : List Site :=
  rv_sites% KA.snapshot [0xffffffff80258d0c, 0xffffffff80258d16]

def pop : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258d16, 0xffffffff80258d36,
    0xffffffff80258b82, 0xffffffff80258b8c]

def rows := code prepare ++ Copy.rows ++ code release ++ pop

theorem count : rows.length = 69 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Publish
