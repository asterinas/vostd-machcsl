import M0.Code.AllocatorImage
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

def pull := rv_sites% KA.allocatorSnapshot [entry,entry+0x8]
def choose := rv_sites% KA.allocatorSnapshot [entry+0x8,retryPC]

def peek := rv_sites% KA.allocatorSnapshot [retryPC,entry+0x14]
def readThird := rv_sites% KA.allocatorSnapshot [entry+0x14,entry+0x2a]
def exhausted := rv_sites% KA.allocatorSnapshot [entry+0x2a,entry+0x30]

def jumpSkip := rv_sites% KA.allocatorSnapshot [bypassPC,spillPC]

def spill := rv_sites% KA.allocatorSnapshot [spillPC,secondPC]

def pick := rv_sites% KA.allocatorSnapshot [secondPC,entry+0x56]
def testEnd := rv_sites% KA.allocatorSnapshot [entry+0x56,entry+0x5c]
def readHigh := rv_sites% KA.allocatorSnapshot [entry+0x5c,entry+0x70]
def again := rv_sites% KA.allocatorSnapshot [entry+0x70,entry+0x78]
def compare := rv_sites% KA.allocatorSnapshot [entry+0x78,entry+0x7c]
def jumpRight := rv_sites% KA.allocatorSnapshot [entry+0x7c,skipPC]

def skipHigh := rv_sites% KA.allocatorSnapshot [skipPC,firstPC]

def lowDone := rv_sites% KA.allocatorSnapshot [firstPC,entry+0x84]
def readLow := rv_sites% KA.allocatorSnapshot [entry+0x84,entry+0x9a]
def chooseLoaded := rv_sites% KA.allocatorSnapshot [entry+0x9a,entry+0x9e]
def lowAgain := rv_sites% KA.allocatorSnapshot [entry+0x9e,entry+0xa4]
def lowRight := rv_sites% KA.allocatorSnapshot [entry+0xa4,cutPC]

def highHead := rv_sites% KA.allocatorSnapshot [cutPC,entry+0xb2]
def highBefore := rv_sites% KA.allocatorSnapshot [entry+0xb2,entry+0xb8]
def active := rv_sites% KA.allocatorSnapshot [entry+0xb8,entry+0xc4]
def activeTrim := rv_sites% KA.allocatorSnapshot [entry+0xc4,entry+0xc6]
def highAfter := rv_sites% KA.allocatorSnapshot [entry+0xc6,entry+0xce]
def highEmpty := rv_sites% KA.allocatorSnapshot [entry+0xce,entry+0xd2]
def inactive := rv_sites% KA.allocatorSnapshot [entry+0xd2,entry+0xde]
def trim := rv_sites% KA.allocatorSnapshot [entry+0xde,sendPC]

def send := rv_sites% KA.allocatorSnapshot [sendPC,entry+0xe8]

def backup := rv_sites% KA.allocatorSnapshot [backupPC,pushPC]

def pad := rv_sites% KA.allocatorSnapshot [pushPC,entry+0x10a]
def writeThird := rv_sites% KA.allocatorSnapshot [entry+0x10a,entry+0x118]
def stage := rv_sites% KA.allocatorSnapshot [entry+0x118,entry+0x126]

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
