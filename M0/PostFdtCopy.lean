import M0.PostFdtRows
import M0.PostFdtBlock
import M0.RustFdtPacked

/-! The unwrap succeeded. Move the seven LD-sized words returned
by the constructor into the argument to the first `Once` initializer. -/

namespace M0.Rust.PostFdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped
open MachCSL.Block

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def series (a : Addr) (n : Nat) (w : Nat → Addr) : Slots :=
  (List.range n).map fun i => (a + BitVec.ofNat 64 (8 * i), w i)

def copyRegs (r : RegMap) (w : Nat → Addr) : RegMap :=
  let r := (r.set 2 stackVA).set 10 dtbVA
  let r := (((r.set 10 (w 4)).set 11 (w 5)).set 12 (w 6)).set 13 (w 0)
  let r := ((r.set 14 (w 1)).set 15 (w 2)).set 16 (w 3)
  let r := (r.set 10 0xffffffff8028c73c).set 10 0xffffffff8028c1f0
  ((r.set 11 0xffffffff80244f88).set 1 0xffffffff80258746).set 1 0xffffffff8026074e

def packed (len : Addr) (w : Fdt.Words) := Fdt.packAt dtbVA len w

theorem copyCheck (r : RegMap) (len : Addr) (w : Fdt.Words) (old : Nat → Addr) :
    run fdtReturn ⟨r.set 2 stackVA,
      series Fdt.resultPA 7 (packed len w) ++ series copyPA 7 old⟩ copyRows =
    some (0xffffffff80258994, ⟨copyRegs r (packed len w),
      series Fdt.resultPA 7 (packed len w) ++ series copyPA 7 (packed len w)⟩) := by
  rfl

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem cells_seven (a : Addr) (w : Nat → Addr) :
    Block.cells (GF := GF) (series a 7 w) = words a 7 w := by
  rfl

theorem copyPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = stackVA) (len : Addr) (w : Fdt.Words) (old : Nat → Addr) :
    path (GF := GF) cpu c fdtReturn
      iprop(gprFile cpu r ∗ Fdt.resultPacked dtbVA len w ∗ words copyPA 7 old)
      copyRows 0xffffffff80258994
      iprop(gprFile cpu (copyRegs r (packed len w)) ∗
        Fdt.resultPacked dtbVA len w ∗ words copyPA 7 (packed len w)) := by
  rw [show Fdt.resultPacked (GF := GF) dtbVA len w = words Fdt.resultPA 7 (packed len w) by rfl]
  have hs : r.set 2 stackVA = r := by
    rw [← hsp, RegMap.get_ne _ _ (by decide), RegMap.set_self]
  have h := certify cpu c hc _ _ _ _ _ (copyCheck r len w old)
  refine h.consequence ?_ ?_
  · unfold State.own
    simp only [hs]
    iintro ⟨Hr, Hres, Hslot⟩
    iframe Hr
    iapply (Block.cells_append _ _).2
    rw [cells_seven, cells_seven]
    iframe Hslot
    iexact Hres
  · unfold State.own
    iintro ⟨Hr, Hxs⟩
    iframe Hr
    icases (Block.cells_append _ _).1 $$ Hxs with ⟨Hres, Hslot⟩
    rw [cells_seven, cells_seven]
    iframe Hslot
    iexact Hres

end M0.Rust.PostFdt
