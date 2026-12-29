import M0.Layout.DecodedAddress
import M0.Code.Image
import M0.Code.InitImage

/-! Addresses of anonymous constants used by the FDT parser. The offsets
select the instructions forming each pointer. The contents of the target
spans and the actual execution of these instructions are checked separately. -/
namespace M0.FdtKeys

def chosen := rv_addr% KA.snapshot [KA.chosen + 0x24, KA.chosen + 0x2c]
def memory := rv_addr% KA.snapshot [KA.fdtMemory + 8, KA.fdtMemory + 12]
def cells := rv_addr% KA.snapshot [KA.cellSizes + 0x6c, KA.cellSizes + 0x70]
def regName := rv_addr% KA.snapshot [KA.nodeReg + 0xa8, KA.nodeReg + 0xb0]
def utf8 := rv_addr% KA.snapshot [KA.fromUtf8 + 0x3a, KA.fromUtf8 + 0x3e]
-- The second instruction is an LD with the same signed I-type displacement.
def mask := rv_addr% KA.snapshot [KA.fromUtf8 + 0xa6, KA.fromUtf8 + 0xaa]
def cpus := rv_addr% KA.initSnapshot [KA.cpus + 0x12, KA.cpus + 0x16]
def cpu := rv_addr% KA.initSnapshot [KA.extensionInit + 0x1de, KA.extensionInit + 0x1e2]
def table := rv_addr% KA.initSnapshot [KA.extensionInit + 0x2ec, KA.extensionInit + 0x2f0]
def isa := rv_addr% KA.initSnapshot [KA.extensionInit + 0x3a0, KA.extensionInit + 0x3a4]

end M0.FdtKeys
