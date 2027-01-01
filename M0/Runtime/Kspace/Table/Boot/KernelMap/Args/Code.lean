import M0.Code.TableKernelImage
import M0.Runtime.Kspace.Table.Cursor.Copy.Code

/-! Reload the kernel cursor header and call largest_pages. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap.Args
open MachCSL M0.Early

def entry := rv_pc% KA.initKernelTable [393]
def savePC := rv_pc% KA.initKernelTable [396]
def setupPC := rv_pc% KA.initKernelTable [400]
def callPC := rv_pc% KA.initKernelTable [404]
def returnPC := rv_pc% KA.initKernelTable [406]
def load := rv_sites% KA.tableKernelSnapshot [entry,savePC]
def save := rv_sites% KA.tableKernelSnapshot [savePC,setupPC]
def args := rv_sites% KA.tableKernelSnapshot [setupPC,returnPC]
def sites := (load ++ save) ++ args
def rows := code sites

end M0.Runtime.Kspace.Table.Boot.KernelMap.Args
