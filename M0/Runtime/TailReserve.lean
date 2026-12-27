import M0.Runtime.TailMemory
import M0.Memory.Reuse

/-! The compressed instruction immediately before infoSlow shares its
last two fetch bytes with the first instruction of the earlier Once path.
Reuse the two frozen bytes, and reserve just the other two from free RAM. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def shared : List PAddr := BootImage.window (phys KA.infoSlow) 2

def fresh (xs : Switch.Code) : Bool :=
  (pcs xs).all fun a =>
    if a == phys KA.infoSlow - 2 then tailStatic.allows a 2 else tailStatic.allows a 4

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

private theorem shared_old : SharedCode rows shared := by
  intro a ha
  refine ⟨phys KA.infoSlow, by decide +kernel, BootWindow.ram (by decide +kernel), ?_⟩
  have h := (BootImage.mem_window (a := phys KA.infoSlow) (n := 2)
    (BootWindow.ram (by decide +kernel))).mp ha
  apply (BootImage.mem_window (a := phys KA.infoSlow) (n := 4) (BootWindow.ram (by decide +kernel))).mpr
  omega

private theorem unread_free {img : Image} {xs : Switch.Code}
    (fits : img.fits i.config = true) (hc : Parser img)
    (layout : img.codeLayout xs = true) (alloc : fresh xs = true)
    (below : (pcs xs).all (fun a => decide (a.toNat + 4 ≤ Bss.startPA.toNat + Bss.size)) = true) :
    ∀ a ∈ unread xs shared, i.tailPool.free a.toNat := by
  intro a ha
  obtain ⟨h, unshared⟩ := List.mem_filter.mp ha
  obtain ⟨pc, hp, hm⟩ := List.mem_flatMap.mp h
  simp only [Image.codeLayout, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at layout
  obtain ⟨lo, hi⟩ := (BootImage.mem_window (layout pc hp).1).mp hm
  have top := of_decide_eq_true (List.all_eq_true.mp below pc hp)
  have ok := List.all_eq_true.mp alloc pc hp
  split at ok
  · rename_i eq
    have short : a.toNat < pc.toNat + 2 := by
      apply Classical.byContradiction
      intro h
      have no : a ∉ shared := by simpa using unshared
      apply no
      apply (BootImage.mem_window (a := phys KA.infoSlow) (n := 2)
        (BootWindow.ram (by decide +kernel))).mpr
      have e : pc.toNat + 2 = (phys KA.infoSlow).toNat := by
        rw [beq_iff_eq.mp eq]
        decide +kernel
      omega
    exact i.tailPool.sound (i.tailKeeps hc fits pc 2 (by omega) ok) _ lo short
  exact i.tailPool.sound (i.tailKeeps hc fits pc 4 top ok) _ lo hi

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem tailReserve (k : Fin i.config.harts) (img : Image) {xs : Switch.Code}
    (fits : img.fits i.config = true) (hc : Parser img)
    (layout : img.codeLayout xs = true) (alloc : fresh xs = true)
    (below : (pcs xs).all (fun a => decide (a.toNat + 4 ≤ Bss.startPA.toNat + Bss.size)) = true)
    (f : RegFile) (firmware : BootImage) (rest : IProp GF) :
    let real := i.initial img firmware
    real.pool i.tailPool.free ∗ i.tailFrame k img f rest ⊢
      |==> (windows img xs ∗ real.pool (i.tailPool.takeRows xs).free ∗ i.tailFrame k img f rest) := by
  have reserve := img.extendCode (GF := GF) (i.loaded img firmware fits) rows xs shared layout
    shared_old (i.unread_free fits hc layout alloc below)
  dsimp only
  rw [show (i.tailPool.takeRows xs).free = afterRows i.tailPool.free xs by rfl]
  unfold tailFrame
  iintro ⟨Hpool, #Hold, Hframe⟩
  imod reserve $$ [Hpool] with ⟨Hcode, Hpool⟩
  · iframe Hold Hpool
  imodintro
  iframe Hcode Hpool Hold Hframe

end M0.Runtime.Input
