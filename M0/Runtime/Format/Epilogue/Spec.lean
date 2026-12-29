import M0.Runtime.Format.Hex

/-! The two formatter invocations share the success epilogue. Both
consume a zero tag. The outer invocation first writes a line feed. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped M0.FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def successPC := KA.fmtWrite+0x194
def restorePC := KA.fmtWrite+0x19a
def loggedPC := KA.writeLog+0xe4

def epilogueBytes : Binary.Snapshot :=
  [⟨(KA.fmtWrite+0x15a).toNat,4,0xa835d119⟩,
   ⟨successPC.toNat,34,0x46fd808261656ce27c027ba27b427ae26a0669a6694664e6740670a64505a0114501⟩]

def finishTags : List Site := rv_sites% snapshot [KA.fmtWrite+0x62,KA.fmtWrite+0x6c]
def finishSites : List Site :=
  rv_sites% epilogueBytes [successPC,successPC+4] ++
  rv_sites% epilogueBytes [restorePC,KA.fmtWrite+0x1b4]

def innerDone : List Site :=
  rv_sites% epilogueBytes [KA.fmtWrite+0x15a,KA.fmtWrite+0x15c] ++
  rv_sites% snapshot [KA.fmtWrite+0x60,KA.fmtWrite+0x62] ++ finishTags
def toNewline := innerDone ++ (finishSites ++ literalSites)
def outerDone := afterText ++ finishTags
def afterNewline := outerDone ++ finishSites
def finalPath := toNewline ++ afterNewline

structure EndBytes (img : Image) (d : LogSite := .metadata) : Prop where
  inner : Literal img (tagAt d+5) 1 0
  length : Literal img (formatString+6) 1 1
  byte : Literal img (formatString+7) 1 10
  outer : Literal img (formatString+8) 1 0

/-- The frame contains the values saved by this invocation. The
offset is measured in doublewords below the outer caller's stack. -/
def SavedAt (xs : Bytes) (r : RegMap) (off : Nat) (d : LogFrame := .metadata) :=
  ∀ j (hj : j < saved.length), read xs (Spill.slot d.top (off+j)) 8 = r.get saved[j]

structure Returned (r q : RegMap) (sp : PAddr) : Prop where
  stack : q.get 2 = sp
  status : q.get 10 = 0
  savedRegs : ∀ k ∈ saved, q.get k = r.get k

end M0.Runtime.Format.Console
