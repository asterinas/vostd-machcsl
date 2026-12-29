import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Traversal.Code
import M0.Runtime.Metadata.Borrow.Unwind.Code

/-! Both recursive returns execute the same SD and compressed jump.
Only these two new windows are needed for the remainder of the walk. -/
namespace M0.Runtime.Metadata.Borrow.Writeback
open MachCSL M0.Bare

def storeRow : Row := rv_row% KA.metadataSnapshot [Update.returnPC]
def storeCode := [(Update.returnPC,storeRow)]
def rows := storeCode ++ Unwind.rows
def allRows := Traversal.throughConversion ++ rows

end M0.Runtime.Metadata.Borrow.Writeback
