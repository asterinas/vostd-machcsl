import M0.DeviceTree.Node.Input

/-! The recursive call receives the six remaining bytes of the
validated path. It splits the final component and leaves the DTB's
mutable cursor untouched. This calculation uses only the stack and
the six bytes in the ELF read-only segment. -/

namespace M0.Runtime.Node.Descendant
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 8000000
set_option maxRecDepth 131072

def label (ro : Bytes) : Bytes := fun i =>
  if i = Find.keyOff + 1 then 99
  else if i = Find.keyOff + 2 then 104
  else if i = Find.keyOff + 3 then 111
  else if i = Find.keyOff + 4 then 115
  else if i = Find.keyOff + 5 then 101
  else if i = Find.keyOff + 6 then 110
  else ro i

theorem label_eq {img : Image} (h : Find.key img = Fdt.ascii "/chosen") :
    label (roBytes img) = roBytes img := by
  change [(roBytes img (Find.keyOff + 0)).toNat,(roBytes img (Find.keyOff + 1)).toNat,
    (roBytes img (Find.keyOff + 2)).toNat,(roBytes img (Find.keyOff + 3)).toNat,
    (roBytes img (Find.keyOff + 4)).toNat,(roBytes img (Find.keyOff + 5)).toNat,
    (roBytes img (Find.keyOff + 6)).toNat] = [47,99,104,111,115,101,110] at h
  simp only [List.cons.injEq, and_true] at h
  funext i
  unfold label
  split
  · subst i; exact BitVec.eq_of_toNat_eq h.2.1.symm
  split
  · subst i; exact BitVec.eq_of_toNat_eq h.2.2.1.symm
  split
  · subst i; exact BitVec.eq_of_toNat_eq h.2.2.2.1.symm
  split
  · subst i; exact BitVec.eq_of_toNat_eq h.2.2.2.2.1.symm
  split
  · subst i; exact BitVec.eq_of_toNat_eq h.2.2.2.2.2.1.symm
  split
  · subst i; exact BitVec.eq_of_toNat_eq h.2.2.2.2.2.2.symm
  rfl

def args (r : RegMap) :=
  let r := (r.set 2 (KA.sp - 0x3340)).set 10 rootOut
  let r := (r.set 11 (KA.sp - 0x31b0)).set 12 (Find.keyVA+1)
  (r.set 13 6).set 14 KA.deviceTree

def initial (r : RegMap) (st ro : Bytes) : Early.State :=
  ⟨args r, [⟨initStackPA, initStackSize, st⟩, ⟨0, 0, fun _ => 0⟩,
    ⟨initRoPA, initRoSize, label ro⟩]⟩

def result (r : RegMap) (st ro : Bytes) :=
  ((localRun program KA.nodeFind (initial r st ro) 21).getD (0, initial r st ro)).2

theorem split_at (r : RegMap) (st ro : Bytes) :
    localRun program KA.nodeFind (initial r st ro) 21 = some ((rv_pc% KA.splitNext [87]), result r st ro) := by
  kernel_rfl

def stack (r : RegMap) (st ro : Bytes) : Bytes :=
  ((result r st ro).mem.headD ⟨0, 0, fun _ => 0⟩).bytes

private theorem shape (r : RegMap) (st ro : Bytes) :
    (result r st ro).mem = [⟨initStackPA, initStackSize, stack r st ro⟩,
      ⟨0, 0, fun _ => 0⟩, ⟨initRoPA, initRoSize, label ro⟩] := by
  kernel_rfl

structure State (r : RegMap) (st : Bytes) : Prop where
  sp : r.get 2 = KA.sp - 0x34f0
  key : r.get 10 = Find.keyVA + 1
  len : r.get 11 = 6
  ra : read st 0xb68 8 = (rv_pc% KA.nodeFind [37])
  out : read st 0xb60 8 = rootOut
  slice : read st 0xb58 8 = KA.sp - 0x31b0
  tree : read st 0xb50 8 = KA.deviceTree

private theorem saved (st : Bytes) (i : Nat) (v : PAddr)
    (h0 : st (i+0) = nthByte (n := 8) v 0 := by kernel_rfl)
    (h1 : st (i+1) = nthByte (n := 8) v 1 := by kernel_rfl)
    (h2 : st (i+2) = nthByte (n := 8) v 2 := by kernel_rfl)
    (h3 : st (i+3) = nthByte (n := 8) v 3 := by kernel_rfl)
    (h4 : st (i+4) = nthByte (n := 8) v 4 := by kernel_rfl)
    (h5 : st (i+5) = nthByte (n := 8) v 5 := by kernel_rfl)
    (h6 : st (i+6) = nthByte (n := 8) v 6 := by kernel_rfl)
    (h7 : st (i+7) = nthByte (n := 8) v 7 := by kernel_rfl) :
    read st i 8 = v := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  rw [nth_read _ _ _ _ hj]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private theorem ready (r : RegMap) (st ro : Bytes) : State (result r st ro).regs (stack r st ro) := by
  let t := (result r st ro).regs
  have v : (t.get 2 == KA.sp - 0x34f0 && t.get 10 == Find.keyVA + 1 && t.get 11 == 6) = true := by
    dsimp only [t]
    kernel_rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at v
  exact ⟨v.1.1,v.1.2,v.2,
    saved (stack r st ro) 0xb68 (rv_pc% KA.nodeFind [37]),
    saved (stack r st ro) 0xb60 rootOut,
    saved (stack r st ro) 0xb58 (KA.sp - 0x31b0),
    saved (stack r st ro) 0xb50 KA.deviceTree⟩

private theorem preserved (r : RegMap) (st ro : Bytes) :
    read (stack r st ro) 0xe50 8 = read st 0xe50 8 ∧
    read (stack r st ro) 0xe58 8 = read st 0xe58 8 := by
  constructor <;> kernel_rfl

theorem splitPath (c : Context) (r : RegMap) (st ro : Bytes) :
    ∃ r' st',
      program.run c.bank KA.nodeFind
        (frame (args r) st (c.blob :: ⟨initRoPA, initRoSize, label ro⟩ :: c.rest)) 21 =
          some ((rv_pc% KA.splitNext [87]), frame r' st' (c.blob :: ⟨initRoPA, initRoSize, label ro⟩ :: c.rest)) ∧
      State r' st' ∧ read st' 0xe50 8 = read st 0xe50 8 ∧ read st' 0xe58 8 = read st 0xe58 8 := by
  refine ⟨_, _, ?_, ready r st ro, preserved r st ro⟩
  have h := c.run (split_at r st ro)
  rw [Context.expand, Context.expand, shape] at h
  exact h

end M0.Runtime.Node.Descendant
