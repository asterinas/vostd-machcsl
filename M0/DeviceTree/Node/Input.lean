import M0.DeviceTree.Node.Split
import M0.Runtime.Segments

/-! Instantiate the slash split on the live stack, using only the ELF
key and the same placement constraints as the boot proof. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

theorem call_regs (pa : PAddr) (dt : File) (r : RegMap) :
    callRegs (Find.regs pa dt r) = Find.regs pa dt r := by
  unfold callRegs
  rw [set_known _ 2 _ (by kernel_rfl), set_known _ 11 _ (by kernel_rfl),
    set_known _ 12 _ (by kernel_rfl), set_known _ 13 _ (by kernel_rfl),
    set_known _ 14 _ (by kernel_rfl)]

theorem slash_eq {img : Image} (h : Find.key img = Fdt.ascii "/chosen") :
    slash (roBytes img) = roBytes img := by
  have hx : (roBytes img Find.keyOff).toNat = 47 := by
    have hh := congrArg List.head? h
    exact Option.some.inj hh
  funext j
  unfold slash
  split
  · subst j
    exact BitVec.eq_of_toNat_eq hx.symm
  rfl

theorem descriptor (img : Image) (pa : PAddr) (dt : File) (r : RegMap) :
    read (Find.stack img pa dt r) 0xe50 8 = Find.ptr pa dt ∧
    read (Find.stack img pa dt r) 0xe58 8 = Find.length pa dt := by
  constructor
  · apply bv_eq_of_bytes (n := 8)
    intro j hj
    rw [nth_read _ _ _ _ hj, Find.stack, write, ite_eq_right (by omega), write,
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · apply bv_eq_of_bytes (n := 8)
    intro j hj
    rw [nth_read _ _ _ _ hj, Find.stack, write, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The result record passed by the caller of find_node. -/
def rootOut := KA.sp - 0x31e8

def blob (pa : PAddr) (dt : File) : Span := ⟨pa, dt.size, Dtb.byte dt⟩

/-- The global FDT record comes after the read-only image. -/
def Published (pa : PAddr) (dt : File) (m : Memory) : Prop :=
  ∃ ro rest, m = ⟨initRoPA, initRoSize, ro⟩ :: ⟨Rust.PostFdt.globalPA, 56, Find.raw pa dt⟩ :: rest

/-- The read-only bytes stay tied to the image across all parser calls. -/
def PublishedFrom (pa : PAddr) (dt : File) (m : Memory) (img : Image) : Prop :=
  ∃ rest, m = ⟨initRoPA, initRoSize, roBytes img⟩ ::
    ⟨Rust.PostFdt.globalPA, 56, Find.raw pa dt⟩ :: rest

theorem PublishedFrom.descriptor {pa : PAddr} {dt : File} {m : Memory} {img : Image}
    (h : PublishedFrom pa dt m img) : Published pa dt m := by
  obtain ⟨rest,rfl⟩ := h
  exact ⟨_,rest,rfl⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem bounds (ok : i.tailOK img = true) :
    localBank.Within i.config.ram ∧ localBank.limit ≤ pa.toNat := by
  simp only [Input.tailOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have lo : i.config.ram.base ≤ i.config.kernelFloor := Nat.le_add_right _ _
  have hi : localBank.limit ≤ pa.toNat :=
    Nat.le_trans (show localBank.limit ≤ Input.Tail.apPA.toNat by decide +kernel)
      (Nat.le_trans (Nat.le_add_right _ _) ok.2)
  refine ⟨⟨Nat.le_trans (Nat.le_trans lo ok.1.2) (by decide +kernel), ?_⟩, hi⟩
  exact Nat.le_trans hi (Nat.le_of_lt i.placement)

theorem splitInput (ok : i.tailOK img = true) (key : Find.key img = Fdt.ascii "/chosen")
    (f : RegFile) :
    ∃ r st m,
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) 19 =
        some ((rv_pc% KA.nodeFind [38]), frame r st (blob pa dt :: m)) ∧
      Split r ∧ Slash st ∧ read st 0xe50 8 = Find.ptr pa dt ∧ read st 0xe58 8 = Find.length pa dt ∧
      r.get 8 = rootOut ∧ PublishedFrom pa dt m img := by
  let base := Input.atChosen pa dt f
  let c : Context := ⟨i.config.ram, blob pa dt, (i.tailMem k img f base (firstRegs f)).drop 3,
    (bounds i ok).1, (bounds i ok).2⟩
  obtain ⟨r, st, run, split, slash, out, ptr, len⟩ :=
    splitPath c (Find.regs pa dt base) (Find.stack img pa dt base) (roBytes img)
  rw [call_regs, slash_eq key] at run
  exact ⟨r, st, ⟨initRoPA, initRoSize, roBytes img⟩ :: c.rest, run, split, slash,
    ptr.trans (descriptor _ _ _ _).1, len.trans (descriptor _ _ _ _).2,
    out, ⟨c.rest.drop 1, rfl⟩⟩

end M0.Runtime.Node
