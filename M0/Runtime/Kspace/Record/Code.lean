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
def returnPC := entry + 12
def callee := KA.initKernelTable
def testPC := callee + 0x18
def bodyPC := callee + 0x2a
def msgPC := callee + 0x38
def messagePtr := rv_addr% KA.allocatorSnapshot [msgPC,msgPC+4]
def callPC := callee + 0x6c
def exitPC := callee + 0x74

def caller := rv_sites% KA.allocatorSnapshot [entry,returnPC]
def save := rv_sites% KA.allocatorSnapshot [callee,testPC]
def test := rv_sites% KA.allocatorSnapshot [testPC,bodyPC]
def header := rv_sites% KA.allocatorSnapshot [bodyPC,msgPC]
def body := rv_sites% KA.allocatorSnapshot [msgPC,exitPC]
def sites := caller ++ save ++ test ++ header ++ body
def rows := code sites

theorem size : rows.length = 46 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Record
