import M0.Layout.DecodedAddress
import M0.Code.Image
import M0.Code.InitImage

/-! Addresses of anonymous constants used by the FDT parser. The offsets
select the instructions forming each pointer. The contents of the target
spans and the actual execution of these instructions are checked separately. -/
namespace M0.FdtKeys

def chosen := rv_addr% KA.snapshot [(rv_pc% KA.chosen [14]), (rv_pc% KA.chosen [17])]
def memory := rv_addr% KA.snapshot [(rv_pc% KA.fdtMemory [4]), (rv_pc% KA.fdtMemory [5])]
def cells := rv_addr% KA.snapshot [(rv_pc% KA.cellSizes [44]), (rv_pc% KA.cellSizes [45])]
def regName := rv_addr% KA.snapshot [(rv_pc% KA.nodeReg [63]), (rv_pc% KA.nodeReg [65])]
def utf8 := rv_addr% KA.snapshot [(rv_pc% KA.fromUtf8 [23]), (rv_pc% KA.fromUtf8 [24])]
-- The second instruction is an LD with the same signed I-type displacement.
def mask := rv_addr% KA.snapshot [(rv_pc% KA.fromUtf8 [53]), (rv_pc% KA.fromUtf8 [54])]
def cpus := rv_addr% KA.initSnapshot [(rv_pc% KA.cpus [9]), (rv_pc% KA.cpus [10])]
def cpu := rv_addr% KA.initSnapshot [(rv_pc% KA.extensionInit [159]), (rv_pc% KA.extensionInit [160])]
def table := rv_addr% KA.initSnapshot [(rv_pc% KA.extensionInit [247]), (rv_pc% KA.extensionInit [248])]
def isa := rv_addr% KA.initSnapshot [(rv_pc% KA.extensionInit [311]), (rv_pc% KA.extensionInit [312])]

end M0.FdtKeys
