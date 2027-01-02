import M0.Code.TableOnceImage
import M0.Code.InitImage
import M0.Runtime.Kspace.Table.Boot.KernelStart.Code

/-! Linked caller and uncontended Once path for the permanent page table.
The retry edge reuses the same LR/SC window. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelOnce
open MachCSL M0.Early

def entry := rv_pc% KA.initKernelTable [485]
def slowPC := rv_pc% KA.initKernelTable [570]
def backPC := rv_pc% KA.initKernelTable [575]
def releasePC := rv_pc% KA.initKernelTable [529]
def acquirePC := rv_pc% KA.kernelTableSlow [9]
def publishPC := rv_pc% KA.kernelTableSlow [17]
def restorePC := rv_pc% KA.kernelTableSlow [97]
def probe := rv_sites% KA.tableOnceSnapshot [entry,rv_pc% KA.initKernelTable [490]]
def call := rv_sites% KA.tableOnceSnapshot [slowPC,backPC]
def save := rv_sites% KA.tableOnceSnapshot [KA.kernelTableSlow,acquirePC]
def atom := rv_code% KA.tableOnceSnapshot [acquirePC,publishPC]
def publish := rv_sites% KA.tableOnceSnapshot [publishPC,rv_pc% KA.kernelTableSlow [25]]
def restore := rv_sites% KA.tableOnceSnapshot [restorePC,rv_pc% KA.kernelTableSlow [104]]
def leave := rv_sites% KA.tableOnceSnapshot [backPC,rv_pc% KA.initKernelTable [576]]
def guard := rv_sites% KA.tableOnceSnapshot [releasePC,rv_pc% KA.initKernelTable [531]]

def slowRows := code save ++ (atom ++ (code publish ++ code restore))
def rows := (code probe ++ code call) ++ (slowRows ++ (code leave ++ code guard))

end M0.Runtime.Kspace.Table.Boot.KernelOnce
