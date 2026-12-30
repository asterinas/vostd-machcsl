import M0.Code.TableCursorImage
import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Guard.Code
import M0.Layout.DecodedAddress

/-! Resume init_kernel_page_table with the new root. The physical
end of RAM determines which locking level the cursor requests. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL M0.Early Metadata

def entry := rv_pc% KA.initKernelTable [44]
def guardPC := rv_pc% KA.initKernelTable [46]
def resumePC := rv_pc% KA.initKernelTable [48]
def testPC := rv_pc% KA.initKernelTable [59]
def smallPC := rv_pc% KA.initKernelTable [60]
def largePC := rv_pc% KA.initKernelTable [66]
def thirdPC := rv_pc% KA.initKernelTable [68]
def setupPC := rv_pc% KA.initKernelTable [69]
def callPC := rv_pc% KA.initKernelTable [75]
def returnPC := rv_pc% KA.initKernelTable [77]
def exitPC := KA.cursorNew
def location := rv_addr% KA.tableCursorSnapshot [setupPC,rv_pc% KA.initKernelTable [72]]

def invoke := rv_sites% KA.tableCursorSnapshot [entry,resumePC]
def inspect := rv_sites% KA.tableCursorSnapshot [resumePC,testPC]
def test := rv_sites% KA.tableCursorSnapshot [testPC,smallPC]
def small := rv_sites% KA.tableCursorSnapshot [smallPC,rv_pc% KA.initKernelTable [62]]
def large := rv_sites% KA.tableCursorSnapshot [largePC,thirdPC]
def third := rv_sites% KA.tableCursorSnapshot [thirdPC,setupPC]
def setup := rv_sites% KA.tableCursorSnapshot [setupPC,returnPC]

def selectRows := code test ++ (code small ++ code third) ++ code large
def suffixRows := code inspect ++ selectRows ++ code setup
def extra := code invoke ++ suffixRows
def rows := (code invoke ++ Borrow.Guard.rows) ++ suffixRows

theorem size : extra.length = 29 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor
