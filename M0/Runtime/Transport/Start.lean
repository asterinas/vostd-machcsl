import M0.Runtime.ReplayStart

/-! The firmware argument in x10 is copied into x13 and saved to the
hart slot. The FDT header reader has overwritten both registers before
find_node. Its scratch registers and saved words are independent of
the selected hart, even for a sparse list of hardware IDs. -/

namespace M0.Runtime
open MachCSL LeanRV64D Rust.Fdt Early

set_option maxHeartbeats 600000
set_option maxRecDepth 65536

private theorem extRegs {r t : RegMap}
    (h : (0#5 :: gprIdxs).map r = (0#5 :: gprIdxs).map t) : r = t := by
  funext i
  apply List.map_inj_left.mp h
  by_cases hi : i = 0
  · simp [hi]
  apply List.mem_cons_of_mem
  have lt := i.isLt
  have nz : i.toNat ≠ 0 := fun eq => hi (BitVec.eq_of_toNat_eq eq)
  have he := gprIdxs_get (i.toNat - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega), BitVec.ofNat_toNat] at he
  exact List.mem_of_getElem? he

private theorem handoff (pa id : PAddr) (f : RegFile) :
    handoffRegs (Reset.landAt id pa f) =
      (handoffRegs (Reset.landAt 0 pa f)).set 10 id := by
  have land (x : PAddr) : hartGprs (Reset.landAt x pa f) =
      withBootArgs ((hartGprs f).set 4 Bare.entryPC) x pa := rfl
  unfold handoffRegs
  rw [land, land]
  funext j
  by_cases hj : j = 10
  · subst j
    rfl
  have hn : 9 ≠ j.toNat - 1 := by
    intro e
    apply hj
    apply BitVec.eq_of_toNat_eq
    change j.toNat = 10
    omega
  simp only [withBootArgs, RegMap.set, ite_eq_right hj, List.getElem?_set,
    List.length_set, ite_eq_right hn]

private theorem throughCall (pa id : PAddr) (r : RegMap) :
    Rust.fdtRegsAt pa (Rust.callRegs (Bss.rustRegs (r.set 10 id))) =
      (Rust.fdtRegsAt pa (Rust.callRegs (Bss.rustRegs r))).set 13 id := by
  funext j
  by_cases h : j = 13 <;> by_cases k : j = 10 <;>
    simp +decide only [Rust.fdtRegsAt, Rust.callRegs, Rust.debugRegs, Rust.beforeAmo,
      Rust.maskRegs, Rust.serialRegs, Rust.prologueRegs, Bss.rustRegs, Bss.atPtr,
      Bss.cursor, M0.finalRegs, Switch.jumpRegs, Bare.fenceRegs, RegMap.get, RegMap.set,
      h, k, ite_false, ite_true]

private theorem dropScratch (r : RegMap) (id : PAddr) (h : Header) :
    returnRegs (r.set 13 id) h = returnRegs r h := by
  have same : (sizeRegs (r.set 13 id) h).set 13 40 = (sizeRegs r h).set 13 40 := by
    apply extRegs
    rfl
  unfold returnRegs bodyRegs parseRegs
  rw [same]
  rfl

private theorem sameHeader (pa id : PAddr) (h : Header) :
    returnRegs (Rust.fdtRegsAt pa (firstRegs (Reset.landAt id pa bootSeed))) h =
    returnRegs (Rust.fdtRegsAt pa (firstRegs (Reset.landAt 0 pa bootSeed))) h := by
  unfold firstRegs
  rw [handoff pa id, throughCall, dropScratch]

namespace Input

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

/-- Drop only the hart slot. The placeholder hart is used to evaluate
the common registers, without demanding that ID zero exists. -/
def commonStart (img : Image) : State :=
  let t := i.resume ⟨0,i.supported.valid.hartsPos⟩ img (Reset.landAt 0 pa bootSeed)
  ⟨t.regs,t.mem.dropLast⟩

theorem commonStart_eq (img : Image) (id : PAddr) :
    i.commonStart img =
    let f := Reset.landAt id pa bootSeed
    let r := atChosen pa dt f
    let q := returnRegs (Rust.fdtRegsAt pa (firstRegs f)) (Dtb.byte dt)
    ⟨Find.regs pa dt r, i.tailBody img (f .x1) r q⟩ := by
  unfold commonStart
  simp only [resume_eq, atChosen, atOnce, tailMem, tailSpans,
    List.dropLast_append_cons, List.dropLast_singleton, List.append_nil, sameHeader pa id]
  rfl

theorem replay_extends (img : Image) :
    i.replayStart k img =
      ⟨(i.commonStart img).regs, (i.commonStart img).mem ++ [hartSpan (i.hart k).val]⟩ := by
  rw [i.commonStart_eq img (bootHid (i.hart k))]
  unfold replayStart
  dsimp only
  rw [resume_eq]
  rfl

end Input
end M0.Runtime
