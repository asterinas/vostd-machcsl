import M0.Runtime.Kspace.Table.DirectMap.Empty.Code
import M0.Runtime.Kspace.Table.Cursor.Code

/-! After the direct-map cursor is dropped, the next call to Cursor::new
requests the virtual array of page descriptors. The four size choices
all join at the same call sequence. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Next
open MachCSL M0.Early

abbrev snapshot := KA.tableResumeSnapshot
def entry := Empty.exitPC
def sizePC := rv_pc% KA.initKernelTable [197]
def gigaPC := rv_pc% KA.initKernelTable [198]
def smallPC := rv_pc% KA.initKernelTable [200]
def fourthPC := rv_pc% KA.initKernelTable [204]
def thirdPC := rv_pc% KA.initKernelTable [206]
def setupPC := rv_pc% KA.initKernelTable [207]
def callPC := rv_pc% KA.initKernelTable [213]
def returnPC := rv_pc% KA.initKernelTable [215]
def exitPC := KA.cursorNew

def location := rv_addr% snapshot [setupPC,rv_pc% KA.initKernelTable [210]]
def prepare := rv_sites% snapshot [entry,sizePC]
def test := rv_sites% snapshot [sizePC,gigaPC]
def giga := rv_sites% snapshot [gigaPC,smallPC]
def small := rv_sites% snapshot [smallPC,fourthPC]
def fourth := rv_sites% snapshot [fourthPC,thirdPC]
def third := rv_sites% snapshot [thirdPC,setupPC]
def setup := rv_sites% snapshot [setupPC,returnPC]

def selectRows := code test ++ code giga ++ code small ++ code fourth ++ code third
def rows := (code prepare ++ selectRows) ++ code setup

theorem size : rows.length = 33 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Next
