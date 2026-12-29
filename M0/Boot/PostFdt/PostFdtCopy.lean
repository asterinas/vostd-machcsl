import M0.Boot.PostFdt.PostFdtRows
import M0.Boot.PostFdt.PostFdtBlock
import M0.DeviceTree.Parser.RustFdtPacked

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
  let r := (r.set 2 stackVA).set 10 (w 0)
  let r := (((r.set 10 (w 4)).set 11 (w 5)).set 12 (w 6)).set 13 (w 0)
  let r := ((r.set 14 (w 1)).set 15 (w 2)).set 16 (w 3)
  let r := (r.set 10 (PcRel.upper (rv_pc% KA.riscv_boot [113]) KA.deviceTree)).set 10 KA.deviceTree
  ((r.set 11 (KA.sp - 0x78)).set 1 (PcRel.upper (rv_pc% KA.riscv_boot [116]) KA.fdtOnce)).set 1 (rv_pc% KA.riscv_boot [118])

abbrev packed := Fdt.packAt dtbVA

private theorem copyTail (r : RegMap) (w old : Nat → Addr) :
    run (fdtReturn + 4) ⟨(r.set 2 stackVA).set 10 (w 0),
      series Fdt.resultPA 7 w ++ series copyPA 7 old⟩ (copyRows.drop 2) =
    some (KA.fdtOnce, ⟨copyRegs r w, series Fdt.resultPA 7 w ++ series copyPA 7 w⟩) := by
  rfl

/-- Cut a symbolic branch before reducing its continuation. -/
private theorem advanceRow (pc : Addr) (i : Row) (s : State) (pf : Addr) (t : State)
    (tail : Switch.Code) (hf : CodeRange pc 4)
    (h : (recover i.op).val.compute pc (i.npc pc) s.regs s.slots kernelWindow = some (pf, t)) :
    run pc s ((pc, i) :: tail) = run pf t tail := by
  rw [run, withWord_eq, ite_eq_left (And.intro rfl hf), h]
  rfl

private theorem unwrap (ptr : Addr) (hn : ptr ≠ 0#64) (r : RegMap) (xs : Slots) :
    (recover copyRows[1].2.op).val.compute (fdtReturn + 2) (fdtReturn + 4) (r.set 10 ptr) xs
      kernelWindow = some (fdtReturn + 4, ⟨r.set 10 ptr, xs⟩) := by
  change (withWord ptr fun x => some
      ((if bcond .BEQ x 0#64 then fdtReturn + 0x4c else fdtReturn + 4),
        (⟨r.set 10 ptr, xs⟩ : State))) = _
  rw [withWord_eq, beq_ne _ hn]
  rfl

theorem copyCheck (ptr : Addr) (hn : ptr ≠ 0#64) (r : RegMap) (len : Addr) (w : Fdt.Words) (old : Nat → Addr) :
    run fdtReturn ⟨r.set 2 stackVA,
      series Fdt.resultPA 7 (Fdt.packAt ptr len w) ++ series copyPA 7 old⟩ copyRows =
    some (KA.fdtOnce, ⟨copyRegs r (Fdt.packAt ptr len w),
      series Fdt.resultPA 7 (Fdt.packAt ptr len w) ++ series copyPA 7 (Fdt.packAt ptr len w)⟩) := by
  let v := Fdt.packAt ptr len w
  let xs := series Fdt.resultPA 7 v ++ series copyPA 7 old
  let q := r.set 2 stackVA
  let u := q.set 10 ptr
  have hd := advanceRow fdtReturn copyRows[0].2 ⟨q, xs⟩ (fdtReturn + 2) ⟨u, xs⟩
    (copyRows.drop 1) (by decide +kernel) (by rfl)
  have hb := advanceRow (fdtReturn + 2) copyRows[1].2 ⟨u, xs⟩ (fdtReturn + 4) ⟨u, xs⟩
    (copyRows.drop 2) (by decide +kernel) (unwrap ptr hn q xs)
  exact hd.trans (hb.trans (copyTail r v old))

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem cells_seven (a : Addr) (w : Nat → Addr) :
    Block.cells (GF := GF) (series a 7 w) = words a 7 w := by
  rfl

theorem copyPath [BootWindow] (ptr : Addr) (hn : ptr ≠ 0#64) (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = stackVA) (len : Addr) (w : Fdt.Words) (old : Nat → Addr) :
    path (GF := GF) cpu c fdtReturn
      iprop(gprFile cpu r ∗ Fdt.resultPacked ptr len w ∗ words copyPA 7 old)
      copyRows KA.fdtOnce
      iprop(gprFile cpu (copyRegs r (Fdt.packAt ptr len w)) ∗
        Fdt.resultPacked ptr len w ∗ words copyPA 7 (Fdt.packAt ptr len w)) := by
  rw [show Fdt.resultPacked (GF := GF) ptr len w = words Fdt.resultPA 7 (Fdt.packAt ptr len w) by rfl]
  have hs : r.set 2 stackVA = r := by
    rw [← hsp, RegMap.get_ne _ _ (by decide), RegMap.set_self]
  have h := certify cpu c hc _ _ _ _ _ (copyCheck ptr hn r len w old)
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
