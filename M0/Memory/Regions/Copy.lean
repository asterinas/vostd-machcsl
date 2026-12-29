import M0.Code.Advance
import M0.Memory.Regions.Frame
import M0.Memory.Regions.Loop
import M0.Memory.Copy

/-! Specialize the record loop to the stack frame and link it with the
first 12 KiB copy. The two arrays have identical bytes on return. -/
namespace M0.Regions
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def callSites : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [32]), (rv_pc% KA.parse_memory_regions [41])]

def returnPC : Addr := rv_next% entry [41]

def loopRows := Fill.rowsAt entry
def invokeRows := code callSites
def bufferRows := loopRows ++ (invokeRows ++ Copy.rows)

def callRegs (r : RegMap) : RegMap :=
  let r := ((r.set 10 destination).set 11 0x3000).set 11 0x3108
  let r := ((r.set 11 source).set 12 0x3000).set 24 destination
  let r := (r.set 20 0x3000).set 1 (PcRel.upper (rv_next% entry [39]) KA.memcpy)
  r.set 1 returnPC

private theorem invoke_check (r : RegMap) :
    let q := r.set 2 (link_addr% (frameSP))
    Early.run (rv_next% entry [32]) ⟨q, []⟩ callSites = some (Copy.entry, ⟨callRegs q, []⟩) := by
  dsimp only
  kernel_rfl

def finished (r : RegMap) (xs : Bytes) : RegMap :=
  Copy.returned (callRegs (r.set 10 limit)) (read (Fill.filled xs) 0x2ff8 8)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
include hc

theorem invoke (r : RegMap) (h : r.get 2 = frameSP) :
    path (GF := GF) cpu c (rv_next% entry [32]) (gprFile cpu r)
      invokeRows Copy.entry (gprFile cpu (callRegs r)) := by
  have hit := invoke_check r
  dsimp only at hit
  rw [show r.set 2 (link_addr% (frameSP)) = r from set_known r _ _ h] at hit
  refine (Early.run_path cpu c hc _ _ _ _ _ hit).consequence ?_ ?_
  · simp only [State.own, owns]
    iintro Hr
    iframe Hr
  · simp only [State.own, owns]
    iintro ⟨Hr, _⟩
    iexact Hr

theorem buffers (r : RegMap) (xs ys : Bytes)
    (hs : r.get 2 = frameSP) (ha : r.get 10 = source) (hb : r.get 11 = limit) :
    path (GF := GF) cpu c fillPC
      iprop(gprFile cpu r ∗ block (phys source) 0x3000 xs ∗ block (phys destination) 0x3000 ys)
      bufferRows returnPC
      iprop(gprFile cpu (finished r xs) ∗ block (phys source) 0x3000 (Fill.filled xs) ∗
        block (phys destination) 0x3000 (Fill.filled xs)) := by
  have hr : CodeRange entry 0x54 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hl := Fill.loop hr r cpu hc 511 source xs (by decide +kernel)
    (by rw [hb]; decide +kernel)
  rw [set_known r _ _ ha, hb, show 24 + 24 * 511 = 0x3000 by decide] at hl
  let dst := iprop(block (GF := GF) (phys destination) 0x3000 ys)
  have hloop := (hl.frame dst).consequence
    (A := iprop(gprFile cpu r ∗ block (phys source) 0x3000 xs ∗ dst))
    (B := iprop(gprFile cpu (r.set 10 limit) ∗ block (phys source) 0x3000 (Fill.filled xs) ∗ dst))
    (by iintro ⟨Hr, Hs, Hd⟩; iframe Hr Hs Hd)
    (by iintro ⟨⟨Hr, Hs⟩, Hd⟩; iframe Hr Hs Hd)
  have hi := invoke cpu hc (r.set 10 limit) hs
  have hm := Copy.memcpy cpu hc (callRegs (r.set 10 limit)) destination source 0x3000
    (Fill.filled xs) ys rfl rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [show jumpPc ((callRegs (r.set 10 limit)).get 1) = returnPC from
    (by change jumpPc returnPC = returnPC; decide +kernel)] at hm
  exact hloop.append ((hi.frame _).append hm)

end M0.Regions
