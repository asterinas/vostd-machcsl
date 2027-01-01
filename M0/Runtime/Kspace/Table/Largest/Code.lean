import M0.Code.TableDescriptorImage
import M0.Runtime.Kspace.Table.DirectMap.Next.Code

/-! The descriptor mapping caller and the successful largest_pages
constructor. The three failed assertions branch outside this path. -/
namespace M0.Runtime.Kspace.Table.Largest
open MachCSL M0.Early

abbrev snapshot := KA.tableDescriptorSnapshot
def entry := KA.largestPages
def firstPC := rv_pc% KA.largestPages [7]
def lengthPC := rv_pc% KA.largestPages [10]
def boundsPC := rv_pc% KA.largestPages [13]
def writePC := rv_pc% KA.largestPages [18]
def restorePC := rv_pc% KA.largestPages [21]
def leavePC := rv_pc% KA.largestPages [24]
def setup := rv_sites% snapshot [entry,firstPC]
def physicalTest := rv_sites% snapshot [firstPC,lengthPC]
def lengthTest := rv_sites% snapshot [lengthPC,boundsPC]
def bounds := rv_sites% snapshot [boundsPC,writePC]
def stores := rv_sites% snapshot [writePC,restorePC]
def leave := rv_sites% snapshot [restorePC,leavePC]
def tests := ((setup ++ physicalTest) ++ lengthTest) ++ bounds
def sites := tests ++ (stores ++ leave)
def rows := code sites

namespace Caller
def entry := rv_pc% KA.initKernelTable [229]
def savePC := rv_pc% KA.initKernelTable [234]
def setupPC := rv_pc% KA.initKernelTable [238]
def callPC := rv_pc% KA.initKernelTable [242]
def returnPC := rv_pc% KA.initKernelTable [244]
def load := rv_sites% snapshot [entry,savePC]
def save := rv_sites% snapshot [savePC,setupPC]
def args := rv_sites% snapshot [setupPC,returnPC]
def sites := (load ++ save) ++ args
def rows := code sites
end Caller

theorem size : rows.length = 24 ∧ Caller.rows.length = 15 ∧
    ((Caller.rows ++ rows).map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Largest
