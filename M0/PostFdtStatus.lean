import M0.PostFdtSegments
import M0.EarlyDecode

/-! The fast paths inspect the low status byte with an acquire fence.
An SB and release fence publish the FDT. The proofs preserve the other
three bytes of the words used by LR.W and SC.W. -/

namespace M0.Rust.PostFdt
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

private def fast : List Early.Site :=
  rv_sites% KA.snapshot [0xffffffff80258994, 0xffffffff802589a2]

private def fast2 : List Early.Site :=
  rv_sites% KA.snapshot [0xffffffff80258b5c, 0xffffffff80258b6e]

private def release : List Early.Site :=
  rv_sites% KA.snapshot [0xffffffff80258a4c, 0xffffffff80258a56]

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
