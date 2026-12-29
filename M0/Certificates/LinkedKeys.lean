import M0.Layout.HartKeys
import M0.Layout.FdtKeys

/-! Read-only addresses used by the symbolic FDT certificates. Each probe
is checked against the corresponding ELF bytes. The pointer table and
the string pool may move as units when the kernel is relinked. -/
namespace M0.LinkedKeys

def fence := KA.roStart + 0x88
def asciiMask := FdtKeys.mask
def overflow := KA.roStart + 0x2a0
def timer := KA.roStart + 0x2df8
def noneKey := HartKeys.noneKey.value
def status := HartKeys.status.value
def cpu := FdtKeys.cpu
def extensions := FdtKeys.table - 0x158
def isa := FdtKeys.isa
def cpus := FdtKeys.cpus

end M0.LinkedKeys
