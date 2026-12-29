import M0.Code.Advance
import M0.Layout.DecodedAddress
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Take.Code

/-! Return from the buddy allocator, pass the metadata segment to
init_kernel_page_table and construct its first informational record. -/
namespace M0.Runtime.Kspace.Record
open MachCSL M0.Early FrameAllocator

def frameShift {width : Nat} := BitVec.signExtend width (rv_addi% KA.allocatorSnapshot [KA.initKernelTable])

def messageText := "Initializing the kernel page table"
def messageSize : PAddr := BitVec.ofNat 64 messageText.utf8ByteSize
/-- The inline formatter encodes its byte count in the upper 63 bits. -/
def len := messageSize * 2 + 1

def entry := Take.returnPC
def returnPC := rv_next% entry [4]
def callee := KA.initKernelTable
def testPC := rv_next% callee [12]
def bodyPC := rv_next% callee [18]
def msgPC := rv_next% callee [22]
def messagePtr := rv_addr% KA.allocatorSnapshot [msgPC,rv_next% msgPC [1]]
def callPC := rv_next% callee [40]
def exitPC := rv_next% callee [42]

def caller := rv_sites% KA.allocatorSnapshot [entry,returnPC]
def save := rv_sites% KA.allocatorSnapshot [callee,testPC]
def test := rv_sites% KA.allocatorSnapshot [testPC,bodyPC]
def header := rv_sites% KA.allocatorSnapshot [bodyPC,msgPC]
def body := rv_sites% KA.allocatorSnapshot [msgPC,exitPC]
def sites := caller ++ save ++ test ++ header ++ body
def rows := code sites

theorem size : rows.length = 46 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Record
