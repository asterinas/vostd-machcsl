import M0.Runtime.Metadata.Borrow.Traversal.Code
import M0.Runtime.Metadata.Borrow.Unwind.Code

/-! Both recursive returns execute the same SD and compressed jump.
Only these two new windows are needed for the remainder of the walk. -/
namespace M0.Runtime.Metadata.Borrow.Writeback
open MachCSL M0.Bare

def snapshot : Binary.Snapshot := [⟨Update.returnPC.toNat,4,0x00a9b023⟩]
def storeRow : Row := rv_row% snapshot [Update.returnPC]
def storeCode := [(Update.returnPC,storeRow)]
def rows := storeCode ++ Unwind.rows
def allRows := Traversal.throughConversion ++ rows

end M0.Runtime.Metadata.Borrow.Writeback
