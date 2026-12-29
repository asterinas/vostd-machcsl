import M0.Runtime.Format.Boot

/-! The first argument of the metadata log is a level. Follow the actual
branch and indirect-call targets up to the first SBI console request.
All skipped bytes and alternative branches are excluded from the rows. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

def levelPC := KA.fmtLevel
def padPC := KA.fmtPad
def writerPC : PAddr := KA.writeStr
def requestPC := writerPC + 0x14

def tags : List Site := rv_sites% KA.formatSnapshot [tagPC,KA.fmtWrite+0x46]
def choose : List Site :=
  rv_sites% KA.formatSnapshot [KA.fmtWrite+0x6c,KA.fmtWrite+0x78] ++
  rv_sites% KA.formatSnapshot [KA.fmtWrite+0x88,KA.fmtWrite+0x90]
def invoke : List Site := rv_sites% KA.formatSnapshot [KA.fmtWrite+0x46,KA.fmtWrite+0x5c]
def level : List Site := rv_sites% KA.formatSnapshot [levelPC,levelPC+0x2e]
def padding : List Site := rv_sites% KA.formatSnapshot [padPC,padPC+0x28]
def emit : List Site := rv_sites% KA.formatSnapshot [padPC+0xda,padPC+0xfe]
def writer : List Site := rv_sites% KA.formatSnapshot [writerPC,requestPC]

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
