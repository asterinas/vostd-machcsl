import M0.Layout.HartKeys
import M0.Layout.FdtKeys

/-! Read-only addresses used by the symbolic FDT certificates. Each probe
is checked against the corresponding ELF bytes. ISA string addresses are
read independently from the pointer table by the candidate generator. -/
namespace M0.LinkedKeys

def asciiMask := FdtKeys.mask
def noneKey := HartKeys.noneKey.value
def status := HartKeys.status.value
def cpu := FdtKeys.cpu
def isa := FdtKeys.isa
def cpus := FdtKeys.cpus

end M0.LinkedKeys
