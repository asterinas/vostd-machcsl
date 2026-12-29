import M0.Layout.AddressPair
import M0.Code.InitImage

/-! String addresses shared by hart counting, the usable-hart filter
and DTB certificates. Each AUIPC/ADDI pair comes from the checked ELF
snapshot, so moving individual keys within .rodata needs no new offsets. -/
namespace M0.HartKeys
open MachCSL M0.Bare M0.Mapped

structure Key where
  pc : Addr
  pair : AddressPair.Pair

def Key.value (k : Key) := AddressPair.target k.pair k.pc
def Key.upper (k : Key) := AddressPair.intermediate k.pair k.pc

private def cpuPC := KA.processorCount + 0x84
def cpu : Key := ⟨cpuPC, rv_row% KA.initSnapshot [cpuPC],
  rv_row% KA.initSnapshot [cpuPC + 4]⟩

private def deviceTypePC := KA.processorCount + 0x8c
def deviceType : Key := ⟨deviceTypePC, rv_row% KA.initSnapshot [deviceTypePC],
  rv_row% KA.initSnapshot [deviceTypePC + 4]⟩

private def regNamePC := KA.processorCount + 0x94
def regName : Key := ⟨regNamePC, rv_row% KA.initSnapshot [regNamePC],
  rv_row% KA.initSnapshot [regNamePC + 4]⟩

private def statusPC := KA.usableHarts + 8
def status : Key := ⟨statusPC, rv_row% KA.initSnapshot [statusPC],
  rv_row% KA.initSnapshot [statusPC + 4]⟩

private def mmuTypePC := KA.usableHarts + 0x8c
def mmuType : Key := ⟨mmuTypePC, rv_row% KA.initSnapshot [mmuTypePC],
  rv_row% KA.initSnapshot [mmuTypePC + 4]⟩

private def noneKeyPC := KA.usableHarts + 0xbe
def noneKey : Key := ⟨noneKeyPC, rv_row% KA.initSnapshot [noneKeyPC],
  rv_row% KA.initSnapshot [noneKeyPC + 4]⟩

end M0.HartKeys
