import M0.Runtime.Transport.Route
import M0.Runtime.Geometry.Scan

/-! The extrema scanner and logger use 53 ordinary blocks before the
serial lock. The 263-instruction list is checked against the actual
dispatcher, including the repeated loop visits. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def entries : List PAddr :=
  [0,0x38,0x42,0x44,0x56,0x62,0x6e,0x56,0x86,0x3f4,
   0x438,0x440,0x44c,0x432,0x438,0x44c,0x432,
   0x438,0x440,0x44c,0x432,0x438,0x44c,0x432,
   0x90,0x9a,0xa6,0xb2,0x9a,0xca,0x458,
   0x49a,0x4a2,0x4aa,0x4b8,0x494,0x49a,0x4aa,0x4b8,0x494,
   0x49a,0x4a2,0x4aa,0x4b8,0x494,0x49a,0x4aa,0x4b8,0x494,
   0xd8,0xf2].map (KA.frameMeta + ·) ++ [KA.writeLog, KA.writeLog + 0x32]

theorem exactSites : program.flatten entries = some FrameMeta.program := by kernel_rfl

theorem blocks : entries.length = 53 := by decide

theorem scanRoute {bank : RamBank} {s t : State} (covered : View.backed bank s.mem)
    (exec : Early.run KA.frameMeta s FrameMeta.program = some (FrameMeta.csrPC,t)) :
    program.run bank KA.frameMeta s 53 = some (FrameMeta.csrPC,t) := by
  rw [← blocks]
  exact Replay.Program.of_sites exactSites (View.sites_bank covered exec)

end M0.Runtime.Metadata
