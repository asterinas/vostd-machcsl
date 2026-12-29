import M0.Code.Advance
import M0.Runtime.Format.Hex

/-! The two formatter invocations share the success epilogue. Both
consume a zero tag. The outer invocation first writes a line feed. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped M0.FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def successPC := rv_pc% KA.fmtWrite [150]
def restorePC := rv_pc% KA.fmtWrite [153]
def loggedPC := rv_pc% KA.writeLog [75]

def finishTags : List Site := rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtWrite [37]),(rv_pc% KA.fmtWrite [40])]
def finishSites : List Site :=
  rv_sites% KA.formatSnapshot [successPC,rv_next% successPC [2]] ++
  rv_sites% KA.formatSnapshot [restorePC,(rv_pc% KA.fmtWrite [166])]

def innerDone : List Site :=
  rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtWrite [124]),(rv_pc% KA.fmtWrite [125])] ++
  rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtWrite [36]),(rv_pc% KA.fmtWrite [37])] ++ finishTags
def toNewline := innerDone ++ (finishSites ++ literalSites)
def outerDone := afterText ++ finishTags
def afterNewline := outerDone ++ finishSites
def finalPath := toNewline ++ afterNewline

structure LineBytes (img : Image) : Prop where
  length : Literal img (formatString+6) 1 1
  byte : Literal img (formatString+7) 1 10
  outer : Literal img (formatString+8) 1 0

structure EndBytes (img : Image) (d : LogSite := .metadata) : Prop where
  inner : Literal img (tagAt d+5) 1 0
  line : LineBytes img

/-- The frame contains the values saved by this invocation. The
offset is measured in doublewords below the outer caller's stack. -/
def SavedAt (xs : Bytes) (r : RegMap) (off : Nat) (d : LogFrame := .metadata) :=
  ∀ j (hj : j < saved.length), read xs (Spill.slot d.top (off+j)) 8 = r.get saved[j]

structure Returned (r q : RegMap) (sp : PAddr) : Prop where
  stack : q.get 2 = sp
  status : q.get 10 = 0
  savedRegs : ∀ k ∈ saved, q.get k = r.get k

end M0.Runtime.Format.Console
