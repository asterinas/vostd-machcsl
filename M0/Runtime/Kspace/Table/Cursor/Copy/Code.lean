import M0.Code.TableCopyImage
import M0.Runtime.Kspace.Table.Cursor.Code

/-! Consume the result of Cursor::new in init_kernel_page_table. -/
namespace M0.Runtime.Kspace.Table.Cursor.Copy
open MachCSL M0.Early

def entry := Cursor.returnPC
def savePC := rv_pc% KA.initKernelTable [82]
def testPC := rv_pc% KA.initKernelTable [85]
def argsPC := rv_pc% KA.initKernelTable [86]
def callPC := rv_pc% KA.initKernelTable [89]
def returnPC := rv_pc% KA.initKernelTable [91]
def exitPC := KA.memcpy

def load := rv_sites% KA.tableCopySnapshot [entry,savePC]
def save := rv_sites% KA.tableCopySnapshot [savePC,testPC]
def test := rv_sites% KA.tableCopySnapshot [testPC,argsPC]
def args := rv_sites% KA.tableCopySnapshot [argsPC,returnPC]
def sites := ((load ++ save) ++ test) ++ args
def rows := code sites

theorem size : rows.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Copy
