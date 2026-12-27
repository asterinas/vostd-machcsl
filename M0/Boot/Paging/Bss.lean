import M0.Boot.Paging.BssPath

/-! From the first high AUIPC's continuation through the jump to Rust.
The returned register map also records gp and the completed BSS cursor. -/

namespace M0.Bss
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [platform : Board] [BootWindow]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

include hc

theorem setup :
    path (GF := GF) cpu c (highPC + 4) (gprFile cpu (M0.finalRegs r)) setupRows
      loopPC (gprFile cpu (atPtr r startVA)) :=
  Links.enter cpu hc linked (M0.finalRegs r) rfl

theorem exitPath :
    path (GF := GF) cpu c exitPC (gprFile cpu (atPtr r endVA))
      exitRows rustPC (gprFile cpu (rustRegs r)) :=
  Links.leave cpu hc linked (M0.finalRegs r)

theorem toRust (bytes : Nat → BitVec 8) :
    path (GF := GF) cpu c (highPC + 4)
      iprop(gprFile cpu (M0.finalRegs r) ∗ region startPA bytes size)
      rows rustPC
      iprop(gprFile cpu (rustRegs r) ∗ region startPA (fun _ => 0) size) :=
  Links.toRust cpu hc linked (M0.finalRegs r) rfl bytes

end M0.Bss
