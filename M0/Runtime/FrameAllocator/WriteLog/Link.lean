import M0.Runtime.FrameAllocator.WriteLog.Proof
import M0.Runtime.Atomic

/-! Use physical byte ownership for the narrow serial-state load. Then
read SSTATUS and acquire the serial lock with the live translation
resource before entering the formatter. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open FrameMeta (csrPC setupPC shiftPC formatPC csrRows atomicRows setupSites formatSites)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {d : Place} {s t : State} {lo hi : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem Built.path (h : Built d s t) :
    Binary.path phys K cpu cfg csrPC (t.own cpu) FrameMeta.logRows KA.fmtWrite ((target t).own cpu) := by
  have off : Binary.path phys K cpu cfg csrPC (t.own cpu) csrRows setupPC
      ((t.set 9 0).own cpu) :=
    M0.Runtime.Atomic.statusBranchWith cpu hc access t csrPC 9 .BEQ 8
      csrRows[0].2 csrRows[1].2 csrRows[2].2
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ h.setupRun
  let r := FrameMeta.prepared (t.regs.set 9 0)
  have update := M0.Runtime.Atomic.serialValidWith cpu hc access r rfl
  have enter : Binary.path phys K cpu cfg shiftPC ((State.mk r t.mem).own cpu)
      atomicRows formatPC ((State.mk (FrameMeta.locked r) (Metadata.acquire t.mem)).own cpu) :=
    M0.Runtime.Atomic.Update.liftWord (Allocation.write_ok h.port 0x102) update
  have call := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ h.callRun
  exact ((off.append setup).append enter).append call

theorem valid (h : Ready s lo hi d) :
    (contract (GF := GF) cpu s lo hi d).Valid phys K cpu cfg := by
  intro img ok
  dsimp only [contract] at ok ⊢
  unfold Binary.resumeAt State.own
  iintro ⟨Hcode,Hc,Hclk,Hp,Hk,⟨Hr,Hm⟩,HΦ⟩
  ihave %byte := Segment.subword (p := Rust.serialPA) (i := 0) h.serial rfl (by decide) $$ Hm
  obtain ⟨t,replay,hb⟩ := assemble h byte
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ replay
  have joined : Binary.path phys K cpu cfg KA.writeLog (s.own cpu) rows KA.fmtWrite
      ((target t).own cpu) := first.append (Built.path cpu hc bank access hb)
  have path := joined img ok
  unfold Binary.resumeAt State.own at path
  iapply path
  iframe Hcode Hc Hclk Hp Hk Hr Hm
  iintro Hc Hclk Hp Hk Hs
  iapply HΦ $$ Hc Hclk Hp Hk
  iexists target t
  iframe Hs
  ipureintro
  exact hb.post h

end M0.Runtime.FrameAllocator.WriteLog
