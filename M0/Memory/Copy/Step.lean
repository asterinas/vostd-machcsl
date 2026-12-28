import M0.Layout.Reference
import M0.Memory.Copy.Spec

/-! A single iteration of the aligned memcpy loop. Keep the hardware
mapping live across the LD and the SD. The returned address chooses
the back edge or the exit according to the updated destination. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def pointers (base : RegMap) (dst src last : Addr) : RegMap :=
  ((base.set 14 dst).set 16 src).set 17 last

theorem bound (base : RegMap) (dst src last : Addr) :
    (pointers base dst src last).get 13 = base.get 13 := rfl

private theorem replaceLast (base : RegMap) (d s x y : Addr) :
    (pointers base d s x).set 17 y = pointers base d s y := by
  funext i
  by_cases h : i = 17#5 <;> simp [pointers, RegMap.set, h]

private theorem moveDst (base : RegMap) (d s x v : Addr) :
    (pointers base d s x).set 14 v = pointers base v s x := by
  funext i
  by_cases h : i = 14#5
  · subst i; rfl
  simp [pointers, RegMap.set, h]

private theorem moveSrc (base : RegMap) (d s x v : Addr) :
    (pointers base d s x).set 16 v = pointers base d v x := by
  funext i
  by_cases h : i = 16#5
  · subst i; rfl
  simp [pointers, RegMap.set, h]

theorem Range.first {a : Addr} {n : Nat} (h : Range a (8 + n)) : Range a 8 :=
  ⟨h.aligned, h.lower, by have := h.upper; omega⟩

theorem Range.inc {a : Addr} (h : Range a 8) : (a + 8).toNat = a.toNat + 8 := by
  have := h.upper
  simp
  omega

theorem Range.rest {a : Addr} {n : Nat} (h : Range a (8 + n)) : Range (a + 8) n := by
  have ha := h.aligned
  have hl := h.lower
  have hu := h.upper
  constructor <;> rw [h.first.inc] <;> omega

theorem Range.pa {a : Addr} (h : Range a 8) :
    inRam (phys a) 8 ∧ (phys a).toNat % 8 = 0 := by
  obtain ⟨ha, hl, hu⟩ := h
  simp [phys, inRam, referenceBase, referenceLimit]
  omega

def branchPC (l : KernelLayout) (base : RegMap) (d : Addr) : Addr :=
  if (d + 8).toNat < (base.get 13).toNat then (l.memcpyImpl + 0x90) else (l.memcpyImpl + 0xa0)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

variable {l : KernelLayout} (loc : Placement l)
include hc loc

theorem load (d s x v : Addr) (hs : Range s 8) :
    path (GF := GF) cpu c (l.memcpyImpl + 0x90)
      iprop(gprFile cpu (pointers r d s x) ∗ bytesPointsTo (phys s) 8 (DFrac.own 1) v)
      (loadAt l) (l.memcpyImpl + 0x94)
      iprop(gprFile cpu (pointers r d s v) ∗ bytesPointsTo (phys s) 8 (DFrac.own 1) v) := by
  have he : (pointers r d s x).get 16 + BitVec.signExtend 64 0#12 = s := by
    rw [show (pointers r d s x).get 16 = s by rfl, show BitVec.signExtend 64 0#12 = 0#64 by decide,
      BitVec.add_zero]
  have hl := execSpecF_ldMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (l.memcpyImpl + 0x90) (l.memcpyImpl + 0x94) 0#12 17 16 (by decide) (pointers r d s x) (phys s) (.own 1) v
    (by rw [he]; exact hs.aligned) hs.pa.1 hs.pa.2
    (by
      rw [he]
      exact translate cpu hc _ _ _ (Or.inr (Or.inl rfl)) ⟨hs.lower, by have := hs.upper; omega, rfl⟩)
  rw [replaceLast] at hl
  unfold loadAt
  refine stepAt hc hl (done cpu _ _ _) (loc.body.atOffset 0x90 rfl (by decide)) ?_
  change l.memcpyImpl + 0x90 + 4 = l.memcpyImpl + 0x94
  rw [BitVec.add_assoc]
  rfl

theorem store (d s v old : Addr) (hd : Range d 8) :
    path (GF := GF) cpu c (l.memcpyImpl + 0x94)
      iprop(gprFile cpu (pointers r d s v) ∗ bytesPointsTo (phys d) 8 (DFrac.own 1) old)
      (storeAt l) (l.memcpyImpl + 0x98)
      iprop(gprFile cpu (pointers r d s v) ∗ bytesPointsTo (phys d) 8 (DFrac.own 1) v) := by
  have he : (pointers r d s v).get 14 + BitVec.signExtend 64 0#12 = d := by
    rw [show (pointers r d s v).get 14 = d by rfl, show BitVec.signExtend 64 0#12 = 0#64 by decide,
      BitVec.add_zero]
  have hw := execSpecF_sdMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (l.memcpyImpl + 0x94) (l.memcpyImpl + 0x98) 0#12 14 17 (pointers r d s v) (phys d) old
    (by rw [he]; exact hd.aligned) hd.pa.1 hd.pa.2
    (by
      rw [he]
      exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
        ⟨hd.lower, by have := hd.upper; omega, rfl⟩)
  rw [show (pointers r d s v).get 17 = v by rfl] at hw
  unfold storeAt
  refine stepAt hc hw (done cpu _ _ _) (loc.body.atOffset 0x94 rfl (by decide)) ?_
  change l.memcpyImpl + 0x94 + 4 = l.memcpyImpl + 0x98
  rw [BitVec.add_assoc]
  rfl

theorem advance (d s v : Addr) :
    path (GF := GF) cpu c (l.memcpyImpl + 0x98) (gprFile cpu (pointers r d s v))
      (advanceAt l) (branchPC l r d) (gprFile cpu (pointers r (d + 8) (s + 8) v)) := by
  have h1 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x98)
    (l.memcpyImpl + 0x9a) 8#12 14 14 (by decide) (pointers r d s v)
  rw [show (pointers r d s v).get 14 = d by rfl, show BitVec.signExtend 64 8#12 = 8 by decide,
    moveDst] at h1
  have h2 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x9a)
    (l.memcpyImpl + 0x9c) 8#12 16 16 (by decide) (pointers r (d + 8) s v)
  rw [show (pointers r (d + 8) s v).get 16 = s by rfl,
    show BitVec.signExtend 64 8#12 = 8 by decide, moveSrc] at h2
  let r' := pointers r (d + 8) (s + 8) v
  have jump : l.memcpyImpl + 0x9c + BitVec.signExtend 64 0x1ff4#13 =
      l.memcpyImpl + 0x90 := by rw [BitVec.add_assoc]; rfl
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x9c) (l.memcpyImpl + 0xa0)
    0x1ff4#13 14 13 (by decide) .BLTU r' (by
      rw [jump]
      exact (loc.body.atOffset 0x90 rfl (by decide)).2.1)
  have hp : (if bcond .BLTU (r'.get 14) (r'.get 13) then
      (l.memcpyImpl + 0x9c) + BitVec.signExtend 64 0x1ff4#13 else (l.memcpyImpl + 0xa0)) = branchPC l r d := by
    rw [show r'.get 14 = d + 8 by rfl, show r'.get 13 = r.get 13 by rfl]
    rw [jump]
    simp [bcond, BitVec.ult, branchPC]
  rw [hp] at hb
  unfold advanceAt
  refine stepAt hc (h1.frameL _) ?_ (loc.body.atOffset 0x98 rfl (by decide)) ?_
  · refine stepAt hc (h2.frameL _) ?_ (loc.body.atOffset 0x9a rfl (by decide)) ?_
    · refine stepAt hc (hb.frameL _) (done cpu _ _ _) (loc.body.atOffset 0x9c rfl (by decide)) ?_
      change l.memcpyImpl + 0x9c + 4 = l.memcpyImpl + 0xa0
      rw [BitVec.add_assoc]
      rfl
    · change l.memcpyImpl + 0x9a + 2 = l.memcpyImpl + 0x9c
      rw [BitVec.add_assoc]
      rfl
  · change l.memcpyImpl + 0x98 + 2 = l.memcpyImpl + 0x9a
    rw [BitVec.add_assoc]
    rfl

end M0.Copy
