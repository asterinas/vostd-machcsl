import M0.Runtime.Kspace.Table.Boot.KernelResume.Code

/-! Instruction windows after loading the root. The last six
instructions are reserved separately for the CSR write, fences and
return. Reserving a window does not execute the corresponding row. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
open MachCSL M0.Early

def claimRow := rv_row% KA.tableActivateSnapshot [refPC]
def testPC := rv_pc% KA.activateKernelTable [12]
def addressPC := rv_pc% KA.activateKernelTable [15]
def packPC := rv_pc% KA.activateKernelTable [22]
def satpPC := rv_pc% KA.activateKernelTable [25]
def overflowPC := rv_pc% KA.activateKernelTable [57]

def check := rv_sites% KA.tableActivateSnapshot [testPC,addressPC]
def address := rv_sites% KA.tableActivateSnapshot [addressPC,packPC]
def pack := rv_sites% KA.tableActivateSnapshot [packPC,satpPC]
def tailSites := address ++ pack
def steps := [(refPC,claimRow)] ++ code check
def rows := steps ++ code tailSites

def write := rv_row% KA.tableActivateSnapshot [satpPC]
def fencePC := rv_pc% KA.activateKernelTable [26]
def flushPC := rv_pc% KA.activateKernelTable [27]
def finishPC := rv_pc% KA.activateKernelTable [28]
def finish := rv_sites% KA.tableActivateSnapshot [finishPC,rv_pc% KA.activateKernelTable [31]]
def switchRows := [(satpPC,write),
  (fencePC,rv_row% KA.tableActivateSnapshot [fencePC]),
  (flushPC,rv_row% KA.tableActivateSnapshot [flushPC])] ++ code finish
def reserve := rows ++ switchRows

end M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
