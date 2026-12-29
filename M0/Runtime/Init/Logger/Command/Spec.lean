import M0.Runtime.Init.Logger.Command.Exchange
import M0.Runtime.Init.Logger.Callback
import M0.Runtime.Init.KernelInit.Stack
import M0.Runtime.Init.Publish.Release
import M0.Layout.PcRel

/-! First call of early_cmdline. The boot information, saved registers
and scratch bytes are arbitrary. On return the low byte marks completion
and the remaining three bytes hold the packed callback result. -/
namespace M0.Logger
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Rust.PostFdt

def start := KA.ostdInit + 0x18
def levelPC := KA.ostdInit + 0x30
def setupPC := levelPC + 4

def argsMem (vs : Bytes) : Memory :=
  [⟨KA.highPA KA.earlyInfo, Copy.infoSize, vs⟩, ⟨earlyPA,4,Publish.bytes 2⟩]

namespace Command

def slowCall := KA.ostdInit + 0x19a
def slowRet := slowCall + 16
def acquiredPC := KA.cmdSlow + 0x3e
def argsPC := KA.cmdSlow + 0x54
def sp := KernelInit.linked.second - 0x20
def stackPA := phys sp
/-- The same stack fragment serves all calls. The saved return address
is the last doubleword of the command-line frame. -/
def scratchSize := (phys KernelInit.linked.second - KernelInit.floor).toNat
def raOffset := (stackPA + 24 - KernelInit.floor).toNat
def infoBase := KA.earlyInfo + 0x3000

def published : BitVec 32 := (packed.extractLsb' 0 24) ++ 2#8
def cached := write (write (write (write (Publish.bytes 1) 1 1 1) 2 1 0) 3 1 8) 0 1 2

theorem complete : read cached 0 4 = published := by decide +kernel

def cache (v : BitVec 32) : Memory := [⟨pa, 4, Publish.bytes v⟩]
def scratch (xs : Bytes) : Span := ⟨KernelInit.floor,scratchSize,xs⟩

def before (r : RegMap) (xs : Bytes) : State := ⟨r, scratch xs :: cache 0⟩

end Command
end M0.Logger
