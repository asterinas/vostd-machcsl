import M0.PostFdtSegments
import M0.EarlyCheck

/-! The fast paths inspect the low status byte with an acquire fence.
An SB and release fence publish the FDT. The proofs preserve the other
three bytes of the words used by LR.W and SC.W. -/

namespace M0.Rust.PostFdt
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

private def fast : List Early.Site :=
  [Early.site 0xffffffff80258994 (.load .lb 12 10 56) fastRows[0].2,
   Early.site 0xffffffff80258998 (.core (.simple (.addi 13 0 2))) fastRows[1].2,
   Early.site 0xffffffff8025899a (.core (.fence 0 2 3 0 0)) fastRows[2].2,
   Early.site 0xffffffff8025899e (.core (.simple (.branch .BNE 12 13 6))) fastRows[3].2]

private def fast2 : List Early.Site :=
  [Early.site 0xffffffff80258b5c (.core (.simple (.lui 12 3))) fast2Rows[0].2,
   Early.site 0xffffffff80258b5e (.core (.simple (.add 12 12 10))) fast2Rows[1].2,
   Early.site 0xffffffff80258b60 (.load .lb 12 12 112) fast2Rows[2].2,
   Early.site 0xffffffff80258b64 (.core (.simple (.addi 13 0 2))) fast2Rows[3].2,
   Early.site 0xffffffff80258b66 (.core (.fence 0 2 3 0 0)) fast2Rows[4].2,
   Early.site 0xffffffff80258b6a (.core (.simple (.branch .BNE 12 13 6))) fast2Rows[5].2]

private def release : List Early.Site :=
  [Early.site 0xffffffff80258a4c (.core (.simple (.addi 11 0 2))) releaseRows[0].2,
   Early.site 0xffffffff80258a4e (.core (.fence 0 3 1 0 0)) releaseRows[1].2,
   Early.site 0xffffffff80258a52 (.store .sb 10 11 56) releaseRows[2].2]

private def bytes (w : BitVec 32) : Early.Bytes := nthByte (n := 4) w

private def single (r : RegMap) (a : Addr) (xs : Early.Bytes) : Early.State := ⟨r, [⟨a, 4, xs⟩]⟩

private theorem fastCheck (r : RegMap) (w : WordArray) :
    Early.run 0xffffffff80258994 (single (copyRegs r w) oncePA (bytes 0)) fast =
    some (0xffffffff802589a4, single (fastRegs r w) oncePA (bytes 0)) := by
  kernel_rfl

private theorem fast2Check (r : RegMap) (w : WordArray) :
    Early.run 0xffffffff80258b5c (single (earlyRegs r w) earlyPA (bytes 0)) fast2 =
    some (0xffffffff80258b70, single (fast2Regs r w) earlyPA (bytes 0)) := by
  kernel_rfl

private theorem releaseCheck (r : RegMap) (w : WordArray) :
    Early.run 0xffffffff80258a4c (single (publishRegs r w) oncePA (bytes 1)) release =
    some (0xffffffff80258a56, single (releaseRegs r w) oncePA (Early.write (bytes 1) 0 1 2)) := by
  kernel_rfl

private theorem update (i : Nat) (hi : i < 4) :
    Early.write (bytes 1) 0 1 2 i = bytes 2 i := by
  match i with
  | 0 | 1 | 2 | 3 => decide +kernel
  | _ + 4 => omega

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem singleOwn (cpu : CPU) (r : RegMap) (a : Addr) (xs : Early.Bytes) :
    Early.State.own (GF := GF) cpu (single r a xs) ⊣⊢
      iprop(gprFile cpu r ∗ Early.block a 4 xs) := by
  simp only [single, Early.State.own, Early.owns, Early.Span.own]
  constructor
  · iintro ⟨Hr, Hx, _⟩
    iframe Hr Hx
  · iintro ⟨Hr, Hx⟩
    iframe Hr Hx

variable (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
include hc

theorem fastPath (r : RegMap) (w : WordArray) :
    path (GF := GF) cpu c 0xffffffff80258994 iprop(gprFile cpu (copyRegs r w) ∗ status oncePA 0)
      fastRows 0xffffffff802589a4 iprop(gprFile cpu (fastRegs r w) ∗ status oncePA 0) :=
  (Early.run_path cpu c hc _ _ _ _ _ (fastCheck r w)).consequence
    (singleOwn ..).2 (singleOwn ..).1

theorem fast2Path (r : RegMap) (w : WordArray) :
    path (GF := GF) cpu c 0xffffffff80258b5c iprop(gprFile cpu (earlyRegs r w) ∗ status earlyPA 0)
      fast2Rows 0xffffffff80258b70 iprop(gprFile cpu (fast2Regs r w) ∗ status earlyPA 0) :=
  (Early.run_path cpu c hc _ _ _ _ _ (fast2Check r w)).consequence
    (singleOwn ..).2 (singleOwn ..).1

theorem releasePath (r : RegMap) (w : WordArray) :
    path (GF := GF) cpu c 0xffffffff80258a4c iprop(gprFile cpu (publishRegs r w) ∗ status oncePA 1)
      releaseRows 0xffffffff80258a56 iprop(gprFile cpu (releaseRegs r w) ∗ status oncePA 2) := by
  have h := Early.run_path cpu c hc _ _ _ _ _ (releaseCheck r w)
  refine h.consequence (singleOwn ..).2 ?_
  exact (singleOwn ..).1.trans (sep_mono .rfl (Early.block_congr update))

end M0.Rust.PostFdt
