import M0.Layout.PcRel
import M0.Runtime.Early.NamedBlocks
import M0.Code.InitImage

/-! The two extrema scans over EarlyBootInfo and the call to the
bootstrap logger. Only include blocks on the checked six-record path. -/
namespace M0.FrameMeta.Sites
open MachCSL LeanRV64D M0.Bare M0.Early

set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def enter : List Site :=
  rv_sites% KA.initSnapshot [KA.frameMeta, (rv_pc% KA.frameMeta [33])]

def testMin : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [33]), (rv_pc% KA.frameMeta [36])]

def skipMin : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [36]), (rv_pc% KA.frameMeta [42])]

def firstMin : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [46]), (rv_pc% KA.frameMeta [49])]

def setupMin : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [354]), (rv_pc% KA.frameMeta [375])]

def testLo : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [377]), (rv_pc% KA.frameMeta [379])]

def maskLo : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [379]), (rv_pc% KA.frameMeta [382])]

def compareLo : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [382]), (rv_pc% KA.frameMeta [384])]

def nextLo : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [375]), (rv_pc% KA.frameMeta [377])]

def restart : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [49]), (rv_pc% KA.frameMeta [53])]

def testMax : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [53]), (rv_pc% KA.frameMeta [56])]

def skipMax : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [56]), (rv_pc% KA.frameMeta [62])]

def firstMax : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [66]), (rv_pc% KA.frameMeta [70])]

def setupMax : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [386]), (rv_pc% KA.frameMeta [407])]

def testHi : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [409]), (rv_pc% KA.frameMeta [411])]

def maskHi : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [411]), (rv_pc% KA.frameMeta [414])]

def compareHi : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [414]), (rv_pc% KA.frameMeta [420])]

def nextHi : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [407]), (rv_pc% KA.frameMeta [409])]

def report : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.frameMeta [70]), (rv_pc% KA.frameMeta [108])]

def dispatch : List Site :=
  rv_sites% KA.initSnapshot [KA.writeLog, (rv_pc% KA.writeLog [11])]

def fallback : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.writeLog [19]), (rv_pc% KA.writeLog [47])]

def all : Blocks :=
  [enter, testMin, skipMin, firstMin, setupMin, testLo, maskLo, compareLo, nextLo,
   restart, testMax, skipMax, firstMax, setupMax, testHi, maskHi, compareHi, nextHi,
   report, dispatch, fallback]

def route : Blocks :=
  let lo := [testLo,maskLo,compareLo,nextLo,testLo,compareLo,nextLo]
  let hi := [testHi,maskHi,compareHi,nextHi,testHi,compareHi,nextHi]
  [enter,testMin,skipMin,testMin,firstMin,setupMin] ++ lo ++ lo ++
  [restart,testMax,skipMax,testMax,firstMax,setupMax] ++ hi ++ hi ++
  [report,dispatch,fallback]

def indices := blockIndices all route

theorem replay_eq : replay all indices = route.flatten := by kernel_rfl

end M0.FrameMeta.Sites
