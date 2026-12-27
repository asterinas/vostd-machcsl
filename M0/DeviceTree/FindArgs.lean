import M0.DeviceTree.FindCall

/-! Recover the Rust slice and the search key at the entry of find_node. -/

namespace M0.Runtime.Find
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def pcs := Chosen.pcs ++ code.map Prod.fst
theorem count : pcs.length = 478 ∧ pcs.Nodup := by decide +kernel

def keyVA := KA.chosen + 0x24 + 0xf000 + 0x3bc
def keyOff := keyVA.toNat - KA.roStart.toNat

def key (img : Image) := (List.range 7).map fun j => (roBytes img (keyOff + j)).toNat

theorem keyRange : physical keyVA = initRoPA + BitVec.ofNat 64 keyOff ∧
    keyOff + 7 ≤ initRoSize := by decide +kernel

private theorem storedPtr (img : Image) (pa : PAddr) (dt : File) (r : RegMap) :
    read (stack img pa dt r) 0xe50 8 = ptr pa dt := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  rw [nth_read _ _ _ _ hj, stack, write, ite_eq_right (by omega), write,
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem storedLen (img : Image) (pa : PAddr) (dt : File) (r : RegMap) :
    read (stack img pa dt r) 0xe58 8 = length pa dt := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  rw [nth_read _ _ _ _ hj, stack, write, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The first argument is the output buffer. The second points to a
slice descriptor stored on the stack. The next two form the path string. -/
structure Args (img : Image) (pa : PAddr) (dt : File) (r : RegMap) : Prop where
  out : (regs pa dt r).get 10 = KA.sp - 0x31e8
  slice : (regs pa dt r).get 11 = KA.sp - 0x31b0
  address : physical ((regs pa dt r).get 11) = initStackPA + 0xe50
  ptr : read (stack img pa dt r) 0xe50 8 = Rust.linearVA pa + BitVec.ofNat 64 (Fdt.word dt 8)
  len : (read (stack img pa dt r) 0xe58 8).toNat = Fdt.word dt 36
  bound : Fdt.word dt 8 + Fdt.word dt 36 ≤ dt.size
  name : (regs pa dt r).get 12 = keyVA
  count : (regs pa dt r).get 13 = 7
  path : key img = Fdt.ascii "/chosen"
  tree : (regs pa dt r).get 14 = KA.deviceTree
  saved : (regs pa dt r).get 19 = pa
  link : (regs pa dt r).get 1 = KA.chosen + 0x3c
  gp : bootGP (regs pa dt r)

theorem args {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) (img : Image) (keyOK : key img = Fdt.ascii "/chosen")
    (r : RegMap) (h : Chosen.Args pa r) : Args img pa dt r := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, i.structureBounds.2.2, rfl, rfl, keyOK, rfl, h.saved, rfl, h.gp⟩
  · change physical (KA.sp - 0x31b0) = _
    decide +kernel
  · rw [storedPtr, ptr, applyWord_eq, base_eq, ← start_eq pa dt]
    simp
  · rw [storedLen, length_eq]

end M0.Runtime.Find
