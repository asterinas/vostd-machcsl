import M0.EarlySchedule
import M0.InitMemEarly

/-! PC-relative and data resources for the linked caller of Fdt::chosen.
The expected constants describe this particular QEMU device tree layout.
The seven returned words comprise the Rust FdtNode read by the caller. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 2000000

def slot (w : Nat) : BitVec 64 :=
  match w with
  | 0 => 0xffff800087e00000
  | 1 => 0x10f6
  | 2 => 0x000010f6d00dfeed
  | 3 => 0x00000f4400000038
  | 4 => 0x0000001100000028
  | 5 => 0x0000000000000010
  | _ => 0x00000f0c000001b2

def startMem (stack ro dt : Bytes) : Memory :=
  [⟨0x80241000, 0x3f28, stack⟩,
   ⟨0x8028c228, 4, nthByte (n := 4) 2⟩,
   ⟨0x8028c1f0, 56, fun j => nthByte (n := 8) (slot (j / 8)) (j % 8)⟩,
   ⟨0x80278b10, 0xaaeb, ro⟩, ⟨0x87e00028, 0x10ce, dt⟩]

def chosenWord (i : Nat) : Addr :=
  match i with
  | 0 => 0xffff800087e00584
  | 1 => 0x6
  | 2 => 0xffffffff8028c1f0
  | 3 => 0xffff800087e0058c
  | 4 => 0x9b8
  | 5 => 0xffff800087e00040
  | _ => 0xf04

def chosenStack (stack : Bytes) : Bytes :=
  fun j => if 0x3ef0 ≤ j ∧ j < 0x3f28 then
      nthByte (n := 8) (chosenWord ((j - 0x3ef0) / 8)) (j % 8)
    else stack j

def returns (r : RegMap) : Prop :=
  r.get 1 = 0xffffffff80258c5c ∧
  r.get 2 = 0xffffffff80241e70 ∧
  r.get 5 = 0x4 ∧
  r.get 6 = 0xf0 ∧
  r.get 7 = 0x30 ∧
  r.get 8 = 0xffffffff8028c540 ∧
  r.get 9 = 0xffffffff8028f5b0 ∧
  r.get 10 = 0x9b8 ∧
  r.get 11 = 0xffff800087e00040 ∧
  r.get 12 = 0xf04 ∧
  r.get 13 = 0xffff800087e00584 ∧
  r.get 14 = 0x6 ∧
  r.get 15 = 0xffffffff8028c1f0 ∧
  r.get 16 = 0xffff800087e0058c ∧
  r.get 17 = 0xffffffffffffffff ∧
  r.get 18 = 0xffffffff80244e80 ∧
  r.get 19 = 0x87e00000 ∧
  r.get 22 = 0xffffffff80244ef0 ∧
  r.get 28 = 0xffffffffffffffbf ∧
  r.get 29 = 0xffffffffffffffc0 ∧
  r.get 30 = 0xf4 ∧
  r.get 31 = 0xffffffffffffff8f

def ready (r : RegMap) : Prop :=
  r.get 2 = 0xffffffff80241e70 ∧ r.get 8 = 0xffffffff8028c540 ∧
  r.get 9 = 0xffffffff8028f5b0 ∧ r.get 11 = 0x87e00000 ∧ r.get 18 = 0x3000

def startRegs (r : RegMap) : RegMap :=
  let r := (r.set 2 0xffffffff80241e70).set 8 0xffffffff8028c540
  ((r.set 9 0xffffffff8028f5b0).set 11 0x87e00000).set 18 0x3000

theorem set_known (r : RegMap) (i : Reg) (v : Addr) (h : r.get i = v)
    (hn : i ≠ 0#5 := by decide +kernel) : r.set i v = r := by
  rw [RegMap.get, ite_eq_right hn] at h
  funext j
  unfold RegMap.set
  split
  · subst j
    exact h.symm
  rfl

theorem startRegs_eq (r : RegMap) (h : ready r) : startRegs r = r := by
  obtain ⟨hp, hs, ht, hd, ho⟩ := h
  simp only [startRegs, set_known r _ _ hp, set_known r _ _ hs, set_known r _ _ ht,
    set_known r _ _ hd, set_known r _ _ ho]

theorem chosenStack_eq (stack : Bytes)
    (h : ∀ i < 7, read stack (0x3ef0 + 8 * i) 8 = chosenWord i) :
    chosenStack stack = stack := by
  funext j
  unfold chosenStack
  split
  · rename_i hj
    rw [← h _ (by omega), nth_read _ _ _ _ (by omega)]
    congr
    omega
  rfl

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def chosenResult (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (stack : Bytes), ⌜returns r⌝ ∗
    State.own cpu ⟨r, startMem (chosenStack stack) ro dt⟩

end M0.Early
