import M0.Code.Advance
import M0.Memory.Regions.Normalize.Align

/-! Reuse the record loop from parse_memory_regions at its second
location, then copy the initialized array to the temporary output. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def callSites : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.normalizeRegions [119]), (rv_pc% KA.normalizeRegions [128])]

def loopBase := base + 0x100

def loopRows := Fill.rowsAt loopBase
def invokeRows := code callSites
def bufferRows := loopRows ++ (invokeRows ++ Copy.rows)

def callRegs (r : RegMap) : RegMap :=
  let r := ((r.set 10 tmp).set 11 0x3000).set 11 0x3018
  let r := ((r.set 11 buf).set 12 0x3000).set 22 tmp
  let r := (r.set 19 0x3000).set 1 (PcRel.upper (rv_next% base [126]) KA.memcpy)
  r.set 1 afterCopy

private theorem invoke_check (r : RegMap) :
    let q := r.set 2 (link_addr% (sp))
    Early.run afterFill ⟨q, []⟩ callSites = some (Copy.entry, ⟨callRegs q, []⟩) := by
  dsimp only
  kernel_rfl

def finished (r : RegMap) (xs : Bytes) : RegMap :=
  Copy.returned (callRegs (r.set 10 bound)) (read (Fill.filled xs) 0x2ff8 8)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
include hc

theorem invoke (r : RegMap) (h : r.get 2 = sp) :
    path (GF := GF) cpu c afterFill (gprFile cpu r)
      invokeRows Copy.entry (gprFile cpu (callRegs r)) := by
  have hit := invoke_check r
  dsimp only at hit
  rw [show r.set 2 (link_addr% (sp)) = r from set_known r _ _ h] at hit
  refine (Early.run_path cpu c hc _ _ _ _ _ hit).consequence ?_ ?_
  · simp only [State.own, owns]
    iintro Hr
    iframe Hr
  · simp only [State.own, owns]
    iintro ⟨Hr, _⟩
    iexact Hr

omit hc [CurCtx] in
theorem preserved (r : RegMap) (xs : Bytes) (h : Align.ready r) :
    Reserved.known (finished r xs) live = true := by
  obtain ⟨a,b,c,_,_,d,e,f⟩ := h
  have hf : (finished r xs).get 2 = sp ∧ (finished r xs).get 8 = Collect.output ∧
      (finished r xs).get 9 = destination ∧ (finished r xs).get 18 = M0.bootConfig.limit ∧
      (finished r xs).get 19 = 0x3000 ∧ (finished r xs).get 20 = 0x48 ∧
      (finished r xs).get 21 = 0 ∧ (finished r xs).get 22 = tmp := ⟨a,b,c,d,rfl,e,f,rfl⟩
  obtain ⟨i,j,k,l,m,n,o,p⟩ := hf
  simp only [Reserved.known, live, liveFor, List.all_cons, List.all_nil, Bool.and_eq_true,
    checkWord_eq, bne_iff_ne, i,j,k,l,m,n,o,p]
  decide +kernel

theorem buffers (r : RegMap) (xs ys : Bytes)
    (hs : r.get 2 = sp) (ha : r.get 10 = buf) (hb : r.get 11 = bound) :
    path (GF := GF) cpu c (rv_next% base [114])
      iprop(gprFile cpu r ∗ block (phys buf) 0x3000 xs ∗ block (phys tmp) 0x3000 ys)
      bufferRows afterCopy
      iprop(gprFile cpu (finished r xs) ∗ block (phys buf) 0x3000 (Fill.filled xs) ∗
        block (phys tmp) 0x3000 (Fill.filled xs)) := by
  have hr : CodeRange loopBase 0x54 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hl := Fill.loop hr r cpu hc 511 buf xs (by decide +kernel)
    (by rw [hb]; decide +kernel)
  rw [set_known r _ _ ha, hb, show 24 + 24 * 511 = 0x3000 by decide] at hl
  let dst := iprop(block (GF := GF) (phys tmp) 0x3000 ys)
  have hloop := (hl.frame dst).consequence
    (A := iprop(gprFile cpu r ∗ block (phys buf) 0x3000 xs ∗ dst))
    (B := iprop(gprFile cpu (r.set 10 bound) ∗ block (phys buf) 0x3000 (Fill.filled xs) ∗ dst))
    (by iintro ⟨Hr, Hs, Hd⟩; iframe Hr Hs Hd)
    (by iintro ⟨⟨Hr, Hs⟩, Hd⟩; iframe Hr Hs Hd)
  have hi := invoke cpu hc (r.set 10 bound) hs
  have hm := Copy.memcpy cpu hc (callRegs (r.set 10 bound)) tmp buf 0x3000
    (Fill.filled xs) ys rfl rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [show jumpPc ((callRegs (r.set 10 bound)).get 1) = afterCopy from
    (by change jumpPc afterCopy = afterCopy; decide +kernel)] at hm
  exact hloop.append ((hi.frame _).append hm)

end M0.Regions.Normalize
