import M0.Runtime.FrameAllocator.Low.Code

/-! The nested iterators subtract the high pool and the empty
third interval. Separate the paths for a fresh region and for
resuming one after a successful add_memory call. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL M0.Early

def entry := Low.exitPC
def retryPC := entry + 0xe
def bypassPC := entry + 0x3a
def spillPC := entry + 0x3e
def secondPC := entry + 0x50
def skipPC := entry + 0x7e
def firstPC := entry + 0x80
def cutPC := entry + 0xac
def sendPC := entry + 0xe2
def backupPC := entry + 0xfe
def pushPC := entry + 0x106
def exitPC := entry + 0x12c

def window : Binary.Snapshot :=
  [⟨entry.toNat,50,0x67e202b7826345891105e3630785008838030008358300b308330047959304b780634589c59d001875936726668676627542⟩,
   ⟨bypassPC.toNat,176,0x844202e6f1638aa2bfb988bef6f8e2e38fc917fd00c537b38d2a8db2fec567e38dc68d32a829f6f8efe38fc917fd00c537b300c57d638dc601067c638d42ef897ce388e2884af13b80e34989a80189de011874630b850088b8830008b803010e08b3004b9813f3eb80e387a2a04901bd7463015406634a89478907186b6304050087b8830007b803979e0044179302f404634789c78d001b77934b058bce4a05f9eef5eaf1c6edc244014a81a81185be⟩,
   ⟨backupPC.toNat,42,0x4789b5eddd8100187593480584564b05e15ae85afca2ec22f8c6f4c2478184368b3afee6e3e388ee886a⟩]

def pull := rv_sites% window [entry,entry+0x8]
def choose := rv_sites% window [entry+0x8,retryPC]

def peek := rv_sites% window [retryPC,entry+0x14]
def readThird := rv_sites% window [entry+0x14,entry+0x2a]
def exhausted := rv_sites% window [entry+0x2a,entry+0x30]

def jumpSkip := rv_sites% window [bypassPC,spillPC]

def spill := rv_sites% window [spillPC,secondPC]

def pick := rv_sites% window [secondPC,entry+0x56]
def testEnd := rv_sites% window [entry+0x56,entry+0x5c]
def readHigh := rv_sites% window [entry+0x5c,entry+0x70]
def again := rv_sites% window [entry+0x70,entry+0x78]
def compare := rv_sites% window [entry+0x78,entry+0x7c]
def jumpRight := rv_sites% window [entry+0x7c,skipPC]

def skipHigh := rv_sites% window [skipPC,firstPC]

def lowDone := rv_sites% window [firstPC,entry+0x84]
def readLow := rv_sites% window [entry+0x84,entry+0x9a]
def chooseLoaded := rv_sites% window [entry+0x9a,entry+0x9e]
def lowAgain := rv_sites% window [entry+0x9e,entry+0xa4]
def lowRight := rv_sites% window [entry+0xa4,cutPC]

def highHead := rv_sites% window [cutPC,entry+0xb2]
def highBefore := rv_sites% window [entry+0xb2,entry+0xb8]
def active := rv_sites% window [entry+0xb8,entry+0xc4]
def activeTrim := rv_sites% window [entry+0xc4,entry+0xc6]
def highAfter := rv_sites% window [entry+0xc6,entry+0xce]
def highEmpty := rv_sites% window [entry+0xce,entry+0xd2]
def inactive := rv_sites% window [entry+0xd2,entry+0xde]
def trim := rv_sites% window [entry+0xde,sendPC]

def send := rv_sites% window [sendPC,entry+0xe8]

def backup := rv_sites% window [backupPC,pushPC]

def pad := rv_sites% window [pushPC,entry+0x10a]
def writeThird := rv_sites% window [entry+0x10a,entry+0x118]
def stage := rv_sites% window [entry+0x118,entry+0x126]

def fetch := pull ++ choose
def initial := fetch ++ jumpSkip ++ pick ++ skipHigh
def first := lowDone ++ readLow ++ chooseLoaded ++ lowAgain ++ lowRight
def compareHigh := highHead ++ highBefore ++ highAfter ++ highEmpty
def clamp := active ++ inactive ++ activeTrim ++ trim
def high := compareHigh ++ clamp ++ spill
def second := pick ++ testEnd ++ readHigh ++ again ++ compare ++ jumpRight
def third := (send ++ backup) ++ pad ++ writeThird ++ stage ++ peek ++ readThird

def added := fetch ++ jumpSkip ++ skipHigh
def sites := added ++ first ++ high ++ second ++ third
def rows := Early.code sites

theorem size : rows.length = 95 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Iterator
