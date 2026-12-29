import M0.Runtime.FrameAllocator.Take.Code

/-! Return from the buddy allocator, pass the metadata segment to
init_kernel_page_table and construct its first informational record. -/
namespace M0.Runtime.Kspace.Record
open MachCSL M0.Early FrameAllocator

def entry := Take.returnPC
def returnPC := entry + 12
def callee := entry + 4 + 0x10000 + 0x4da
def testPC := callee + 0x1c
def bodyPC := callee + 0x2e
def msgPC := callee + 0x3c
def callPC := callee + 0x70
def exitPC := callee + 0x78

def window : Binary.Snapshot :=
  [⟨entry.toNat,14,0x10974da080e70001009785a68522⟩,
   ⟨callee.toNat,122,0xa09750c080e7ffff80970988e636e232fdaef9aa03800693b41606130001861745c176e68513f5aef1aaed82e9b20001669704500593b3d505130001851710b10a2310a1282346050ed0051304c5f76384aa45992c85860300025597892ee6eeeaeaeee6f2e2f6defadafed6e352e74eeb4aef26f322f7067161⟩]

def caller := rv_sites% window [entry,returnPC]
def save := rv_sites% window [callee,testPC]
def test := rv_sites% window [testPC,bodyPC]
def header := rv_sites% window [bodyPC,msgPC]
def body := rv_sites% window [msgPC,exitPC]
def sites := caller ++ save ++ test ++ header ++ body
def rows := code sites

theorem size : rows.length = 48 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Record
