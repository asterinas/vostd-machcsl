import M0.Layout.PcRel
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
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x3f2, KA.frameMeta + 0x430]

def testLo : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x436, KA.frameMeta + 0x43e]

def maskLo : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x43e, KA.frameMeta + 0x44a]

def compareLo : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x44a, KA.frameMeta + 0x452]

def nextLo : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x430, KA.frameMeta + 0x436]

def restart : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x90, KA.frameMeta + 0x9a]

def testMax : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x9a, KA.frameMeta + 0xa6]

def skipMax : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0xa6, KA.frameMeta + 0xba]

def firstMax : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0xca, KA.frameMeta + 0xd8]

def setupMax : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x456, KA.frameMeta + 0x492]

def testHi : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x498, KA.frameMeta + 0x4a0]

def maskHi : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x4a0, KA.frameMeta + 0x4a8]

def compareHi : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x4a8, KA.frameMeta + 0x4ba]

def nextHi : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta + 0x492, KA.frameMeta + 0x498]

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
