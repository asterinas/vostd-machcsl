import M0.Runtime.Early.EarlySchedule
import M0.Code.InitImage

/-! The two extrema scans over EarlyBootInfo and the call to the
bootstrap logger. Only include blocks on the checked six-record path. -/
namespace M0.FrameMeta.Sites
open MachCSL LeanRV64D M0.Bare M0.Early

set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def enter : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta, KA.frameMeta + 0x56]

def testMin : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x56, KA.frameMeta + 0x62]

def skipMin : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x62, KA.frameMeta + 0x76]

def firstMin : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x86, KA.frameMeta + 0x90]

def setupMin : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x3f4, KA.frameMeta + 0x432]

def testLo : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x438, KA.frameMeta + 0x440]

def maskLo : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x440, KA.frameMeta + 0x44c]

def compareLo : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x44c, KA.frameMeta + 0x454]

def nextLo : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x432, KA.frameMeta + 0x438]

def restart : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x90, KA.frameMeta + 0x9a]

def testMax : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x9a, KA.frameMeta + 0xa6]

def skipMax : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0xa6, KA.frameMeta + 0xba]

def firstMax : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0xca, KA.frameMeta + 0xd8]

def setupMax : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x458, KA.frameMeta + 0x494]

def testHi : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x49a, KA.frameMeta + 0x4a2]

def maskHi : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x4a2, KA.frameMeta + 0x4aa]

def compareHi : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x4aa, KA.frameMeta + 0x4bc]

def nextHi : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x494, KA.frameMeta + 0x49a]

def report : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0xd8, KA.frameMeta + 0x146]

def dispatch : List Site :=
  rv_sites% KA.initSnapshot [KA.writeLog, KA.writeLog + 0x20]

def fallback : List Site :=
  rv_sites% KA.initSnapshot [KA.writeLog + 0x32, KA.writeLog + 0x86]

def all : Blocks :=
  [enter, testMin, skipMin, firstMin, setupMin, testLo, maskLo, compareLo, nextLo,
   restart, testMax, skipMax, firstMax, setupMax, testHi, maskHi, compareHi, nextHi,
   report, dispatch, fallback]

def indices : List Nat :=
  [0,1,2,1,3,4, 5,6,7,8, 5,7,8, 5,6,7,8, 5,7,8,
   9,10,11,10,12,13, 14,15,16,17, 14,16,17, 14,15,16,17, 14,16,17,
   18,19,20]

end M0.FrameMeta.Sites
