import M0.Runtime.TailMemory
import M0.Memory.Reuse

/-! Adjacent RVC instructions may share a halfword across proof boundaries.
Check the entire four-byte fetch. Already frozen bytes come from the
earlier instruction windows, and every other byte must be available. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def shared : List PAddr := codeBytes (pcs rows)

/-- Keep the common case of an entirely fresh fetch cheap. A partial
overlap can occur on either side, or the whole fetch can be reused. -/
def fetchCovered (available : PAddr → Nat → Bool) (pc : PAddr) : Bool :=
  available pc 4 || (BootImage.window pc 4).all fun a => shared.contains a || available a 1

def fresh (xs : Switch.Code) : Bool :=
  (pcs xs).all (fetchCovered tailStatic.allows)

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

private theorem shared_old : SharedCode rows shared := by
  intro a ha
  obtain ⟨pc, hp, hm⟩ := List.mem_flatMap.mp ha
  have old : (pcs rows).all (fun p => decide (kernelWindow.contains p 4)) = true := by
    decide +kernel
  exact ⟨pc, hp, BootWindow.ram (of_decide_eq_true (List.all_eq_true.mp old pc hp)), hm⟩

omit [BootWindow] in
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
  rcases Bool.or_eq_true_iff.mp ok with whole | bytes
  · exact i.tailPool.sound (i.tailKeeps hc fits pc 4 top whole) _ lo hi
  have miss : shared.contains a ≠ true := by simpa using unshared
  have single := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp bytes a hm)).resolve_left miss
  exact i.tailPool.sound (i.tailKeeps hc fits a 1 (by omega) single) _ (Nat.le_refl _) (by omega)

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
