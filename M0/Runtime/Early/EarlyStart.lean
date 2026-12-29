import M0.Memory.Init.InitMemParser
import M0.Runtime.Early.EarlyPreserve
import M0.Runtime.Early.EarlySchedule
import M0.Memory.Init.InitMemEarly

/-! PC-relative and data resources for the linked caller of Fdt::chosen.
The expected constants describe this particular QEMU device tree layout.
The seven returned words comprise the Rust FdtNode read by the caller. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 2000000

def slot (w : Nat) : BitVec 64 :=
  match w with
  | 0 => Rust.dtbVA
  | 1 => M0.bootConfig.blobBytes
  | 2 => 0x000010f6d00dfeed
  | 3 => 0x00000f4400000038
  | 4 => 0x0000001100000028
  | 5 => 0x0000000000000010
  | _ => 0x00000f0c000001b2

def startMem (stack ro dt : Bytes) : Memory :=
  [⟨(KA.stackTop - 0x4000), 0x3f28, stack⟩,
   ⟨(KA.highPA KA.deviceTree + 0x38), 4, nthByte (n := 4) 2⟩,
   ⟨(KA.highPA KA.deviceTree), 56, fun j => nthByte (n := 8) (slot (j / 8)) (j % 8)⟩,
   ⟨initRoPA, initRoSize, ro⟩, ⟨dtb + 40, (M0.bootConfig.dtbBytes - 40), dt⟩]

def chosenWord (i : Nat) : Addr :=
  match i with
  | 0 => (Rust.dtbVA + 0x584)
  | 1 => 0x6
  | 2 => KA.deviceTree
  | 3 => (Rust.dtbVA + 0x58c)
  | 4 => 0x9b8
  | 5 => (Rust.dtbVA + 0x40)
  | _ => 0xf04

def chosenStack (stack : Bytes) : Bytes :=
  fun j => if 0x3ef0 ≤ j ∧ j < 0x3f28 then
      nthByte (n := 8) (chosenWord ((j - 0x3ef0) / 8)) (j % 8)
    else stack j

def returns (r : RegMap) : Prop :=
  r.get 1 = (rv_pc% KA.infoSlow [67]) ∧
  r.get 2 = (KA.sp - 0x3190) ∧
  r.get 5 = 0x4 ∧
  r.get 6 = 0xf0 ∧
  r.get 7 = 0x30 ∧
  r.get 8 = KA.earlyInfo ∧
  r.get 9 = (KA.earlyInfo + 0x3070) ∧
  r.get 10 = 0x9b8 ∧
  r.get 11 = (Rust.dtbVA + 0x40) ∧
  r.get 12 = 0xf04 ∧
  r.get 13 = (Rust.dtbVA + 0x584) ∧
  r.get 14 = 0x6 ∧
  r.get 15 = KA.deviceTree ∧
  r.get 16 = (Rust.dtbVA + 0x58c) ∧
  r.get 17 = 0xffffffffffffffff ∧
  r.get 18 = (KA.sp - 0x180) ∧
  r.get 19 = dtb ∧
  r.get 22 = (KA.sp - 0x110) ∧
  r.get 28 = 0xffffffffffffffbf ∧
  r.get 29 = 0xffffffffffffffc0 ∧
  r.get 30 = 0xf4 ∧
  r.get 31 = 0xffffffffffffff8f

def readyAt (blob : Addr) (r : RegMap) : Prop :=
  r.get 2 = (KA.sp - 0x3190) ∧ r.get 8 = KA.earlyInfo ∧
  r.get 9 = (KA.earlyInfo + 0x3070) ∧ r.get 11 = blob ∧ r.get 18 = 0x3000

abbrev ready := readyAt dtb

def startRegsAt (blob : Addr) (r : RegMap) : RegMap :=
  let r := (r.set 2 (KA.sp - 0x3190)).set 8 KA.earlyInfo
  ((r.set 9 (KA.earlyInfo + 0x3070)).set 11 blob).set 18 0x3000

abbrev startRegs := startRegsAt dtb

theorem set_known (r : RegMap) (i : Reg) (v : Addr) (h : r.get i = v)
    (hn : i ≠ 0#5 := by decide +kernel) : r.set i v = r := by
  rw [RegMap.get, ite_eq_right hn] at h
  funext j
  unfold RegMap.set
  split
  · subst j
    exact h.symm
  rfl

theorem startRegsAt_eq (blob : Addr) (r : RegMap) (h : readyAt blob r) : startRegsAt blob r = r := by
  obtain ⟨hp, hs, ht, hd, ho⟩ := h
  simp only [startRegsAt, set_known r _ _ hp, set_known r _ _ hs, set_known r _ _ ht,
    set_known r _ _ hd, set_known r _ _ ho]

theorem startRegs_eq (r : RegMap) (h : ready r) : startRegs r = r := startRegsAt_eq dtb r h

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
  ∃ (r : RegMap) (stack : Bytes), ⌜returns r ∧ bootGP r⌝ ∗
    State.own cpu ⟨r, startMem (chosenStack stack) ro dt⟩

end M0.Early
