import M0.Runtime.Format.Boot

/-! The first argument of the metadata log is a level. Follow the actual
branch and indirect-call targets up to the first SBI console request.
All skipped bytes and alternative branches are excluded from the rows. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

def levelPC := KA.writeLog + 0x46 - 0x1000 - 0x338
def padPC := KA.fmtWrite - 0x272
def writerPC : PAddr := 0xffffffff8025b4a6
def requestPC := writerPC + 0x14

def calls : Binary.Snapshot :=
  [⟨writerPC.toNat, 20, 0x6c503480934e50893962e4442453786aec20d⟩,
   ⟨levelPC.toNat, 46, 0x482300670001731785b6852e62940005460396ba953234868693003517130001f697aa0606130001b61700054503⟩,
   ⟨padPC.toNat, 42, 0x1693cad500d976b3180006b701056903e06ae466e862ec5ef05af456f852fc4ee0cae4a6e8a2ec86711d⟩,
   ⟨(padPC+0xda).toNat, 38, 0x842e830261256d026ca26c426be27b027aa27a4279e2690664a6644660e60186b30361086514⟩]

def tags : List Site := rv_sites% snapshot [tagPC,KA.fmtWrite+0x46]
def choose : List Site :=
  rv_sites% snapshot [KA.fmtWrite+0x6c,KA.fmtWrite+0x78] ++
  rv_sites% snapshot [KA.fmtWrite+0x88,KA.fmtWrite+0x90]
def invoke : List Site := rv_sites% snapshot [KA.fmtWrite+0x46,KA.fmtWrite+0x5c]
def level : List Site := rv_sites% calls [levelPC,levelPC+0x2e]
def padding : List Site := rv_sites% calls [padPC,padPC+0x28]
def emit : List Site := rv_sites% calls [padPC+0xda,padPC+0xfe]
def writer : List Site := rv_sites% calls [writerPC,requestPC]

def sites := tags ++ (choose ++ (invoke ++ (level ++ (padding ++ (emit ++ writer)))))
def route := Replay.basic tagPC sites
def toWriter := extended.insert route

theorem blank : extended.lookup route.pc = none := by
  have empty : program.lookup tagPC = none := by kernel_rfl
  change (program.insert entry).lookup tagPC = none
  rw [Replay.Program.lookup_insert,ite_eq_right (by decide +kernel),empty]

theorem route_step (bank : RamBank) (s : State) :
    toWriter.step bank tagPC s = Early.run tagPC s sites bank :=
  Replay.Program.step_insert extended route bank s

theorem count : route.rows.length = 78 := by kernel_rfl

theorem routeAvailable : Input.fresh route.rows = true := by decide +kernel
theorem routeBelow : (pcs route.rows).all (fun a =>
    decide (a.toNat + 4 ≤ Bss.startPA.toNat + Bss.size)) = true := by decide +kernel
theorem routeCovered : (pcs route.rows).all (fun a =>
    decide (kernelWindow.contains a 4)) = true := by decide +kernel

end M0.Runtime.Format
