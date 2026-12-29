import M0.Code.Advance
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

private def cpuPC := rv_pc% KA.processorCount [42]
def cpu : Key := ⟨cpuPC, rv_row% KA.initSnapshot [cpuPC],
  rv_row% KA.initSnapshot [rv_next% cpuPC [1]]⟩

private def deviceTypePC := rv_pc% KA.processorCount [44]
def deviceType : Key := ⟨deviceTypePC, rv_row% KA.initSnapshot [deviceTypePC],
  rv_row% KA.initSnapshot [rv_next% deviceTypePC [1]]⟩

private def regNamePC := rv_pc% KA.processorCount [46]
def regName : Key := ⟨regNamePC, rv_row% KA.initSnapshot [regNamePC],
  rv_row% KA.initSnapshot [rv_next% regNamePC [1]]⟩

private def statusPC := rv_pc% KA.usableHarts [4]
def status : Key := ⟨statusPC, rv_row% KA.initSnapshot [statusPC],
  rv_row% KA.initSnapshot [rv_next% statusPC [1]]⟩

private def mmuTypePC := rv_pc% KA.usableHarts [51]
def mmuType : Key := ⟨mmuTypePC, rv_row% KA.initSnapshot [mmuTypePC],
  rv_row% KA.initSnapshot [rv_next% mmuTypePC [1]]⟩

private def noneKeyPC := rv_pc% KA.usableHarts [68]
def noneKey : Key := ⟨noneKeyPC, rv_row% KA.initSnapshot [noneKeyPC],
  rv_row% KA.initSnapshot [rv_next% noneKeyPC [1]]⟩

end M0.HartKeys
