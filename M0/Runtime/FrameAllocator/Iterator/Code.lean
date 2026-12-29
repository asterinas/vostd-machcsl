import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Low.Code

/-! The nested iterators subtract the high pool and the empty
third interval. Separate the paths for a fresh region and for
resuming one after a successful add_memory call. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL M0.Early

def entry := Low.exitPC
def retryPC := rv_next% entry [6]
def bypassPC := rv_next% entry [20]
def spillPC := rv_next% entry [22]
def secondPC := rv_next% entry [31]
def skipPC := rv_next% entry [46]
def firstPC := rv_next% entry [47]
def cutPC := rv_next% entry [61]
def sendPC := rv_next% entry [81]
def backupPC := rv_next% entry [92]
def pushPC := rv_next% entry [95]
def exitPC := rv_next% entry [113]

def pull := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [4]]
def choose := rv_sites% KA.allocatorSnapshot [rv_next% entry [4],retryPC]

def peek := rv_sites% KA.allocatorSnapshot [retryPC,rv_next% entry [8]]
def readThird := rv_sites% KA.allocatorSnapshot [rv_next% entry [8],rv_next% entry [14]]
def exhausted := rv_sites% KA.allocatorSnapshot [rv_next% entry [14],rv_next% entry [16]]

def jumpSkip := rv_sites% KA.allocatorSnapshot [bypassPC,spillPC]

def spill := rv_sites% KA.allocatorSnapshot [spillPC,secondPC]

def pick := rv_sites% KA.allocatorSnapshot [secondPC,rv_next% entry [33]]
def testEnd := rv_sites% KA.allocatorSnapshot [rv_next% entry [33],rv_next% entry [35]]
def readHigh := rv_sites% KA.allocatorSnapshot [rv_next% entry [35],rv_next% entry [41]]
def again := rv_sites% KA.allocatorSnapshot [rv_next% entry [41],rv_next% entry [44]]
def compare := rv_sites% KA.allocatorSnapshot [rv_next% entry [44],rv_next% entry [45]]
def jumpRight := rv_sites% KA.allocatorSnapshot [rv_next% entry [45],skipPC]

def skipHigh := rv_sites% KA.allocatorSnapshot [skipPC,firstPC]

def lowDone := rv_sites% KA.allocatorSnapshot [firstPC,rv_next% entry [48]]
def readLow := rv_sites% KA.allocatorSnapshot [rv_next% entry [48],rv_next% entry [54]]
def chooseLoaded := rv_sites% KA.allocatorSnapshot [rv_next% entry [54],rv_next% entry [56]]
def lowAgain := rv_sites% KA.allocatorSnapshot [rv_next% entry [56],rv_next% entry [58]]
def lowRight := rv_sites% KA.allocatorSnapshot [rv_next% entry [58],cutPC]

def highHead := rv_sites% KA.allocatorSnapshot [cutPC,rv_next% entry [63]]
def highBefore := rv_sites% KA.allocatorSnapshot [rv_next% entry [63],rv_next% entry [65]]
def active := rv_sites% KA.allocatorSnapshot [rv_next% entry [65],rv_next% entry [69]]
def activeTrim := rv_sites% KA.allocatorSnapshot [rv_next% entry [69],rv_next% entry [70]]
def highAfter := rv_sites% KA.allocatorSnapshot [rv_next% entry [70],rv_next% entry [73]]
def highEmpty := rv_sites% KA.allocatorSnapshot [rv_next% entry [73],rv_next% entry [75]]
def inactive := rv_sites% KA.allocatorSnapshot [rv_next% entry [75],rv_next% entry [79]]
def trim := rv_sites% KA.allocatorSnapshot [rv_next% entry [79],sendPC]

def send := rv_sites% KA.allocatorSnapshot [sendPC,rv_next% entry [83]]

def backup := rv_sites% KA.allocatorSnapshot [backupPC,pushPC]

def pad := rv_sites% KA.allocatorSnapshot [pushPC,rv_next% entry [97]]
def writeThird := rv_sites% KA.allocatorSnapshot [rv_next% entry [97],rv_next% entry [104]]
def stage := rv_sites% KA.allocatorSnapshot [rv_next% entry [104],rv_next% entry [110]]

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
