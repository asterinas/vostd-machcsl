import M0.DeviceTree.Node.Lookup

/-! Linear scan of a child node name. The compiler keeps the negated
number of bytes already consumed in a2 and compares the number of
remaining bytes against zero on each advance. -/

namespace M0.Runtime.Node.Descendant
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Node.Name (count location index)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def loop := rv_pc% KA.nodeFind [77]
def step := rv_pc% KA.nodeFind [79]
def found := rv_pc% KA.nodeFind [97]

variable [win : Runtime.Stack.Window]

theorem load {bank : RamBank} {r : RegMap} {st : Bytes} {m : Memory}
    {v : PAddr} {x : BitVec 8} (ptr : r.get 14 = v) (byte : Runtime.Stack.ByteAt bank st m v x) :
    program.run bank loop (Runtime.Stack.frame r st m) 1 =
      some (if x = 0 then found else step, Runtime.Stack.frame (r.set 15 (x.setWidth 64)) st m) := by
  have addr : effective r 14 0 = v := by
    rw [effective, ptr, show BitVec.signExtend 64 (0 : BitVec 12) = 0#64 by decide +kernel, BitVec.add_zero]
  rw [one Blocks.nodeFind_at77]
  simp only [sites, Blocks.nodeFind_at77, basic, Option.getD_some]
  rw [Runtime.Stack.byteLoad false 15 14 0 (rv_pc% KA.nodeFind [78]) byte addr]
  change Early.run _ (Runtime.Stack.frame (r.set 15 (x.setWidth 64)) st m) _ _ = _
  by_cases h : x = 0
  · subst x
    rfl
  have cond : bcond .BEQ ((r.set 15 (x.setWidth 64)).get 15) ((r.set 15 (x.setWidth 64)).get 0) =
      false := by
    change (x.setWidth 64 == (0 : PAddr)) = false
    simp only [beq_eq_false_iff_ne]
    intro he
    have hs := congrArg BitVec.toNat he
    simp at hs
    exact h (BitVec.eq_of_toNat_eq (by simp; omega))
  rw [Runtime.Stack.branch .BEQ 15 0 0x3a false step cond, ite_eq_right h]
  rfl

def moved (r : RegMap) (pa : PAddr) (j used : Nat) :=
  let r := (r.set 15 (r.get 23 + count used)).set 12 (count (used+1))
  (r.set 15 (r.get 23 + count used + (-5))).set 14 (location pa (j+1))

theorem advance {bank : RamBank} {r : RegMap} {st : Bytes} {m : Memory}
    {pa : PAddr} {j used left : Nat}
    (ptr : r.get 14 = location pa j) (length : r.get 12 = count used)
    (limit : r.get 23 = index (used + left + 4)) (skip : r.get 25 = 0)
    (space : used + left < 2^64) (room : 1 < left) :
    program.run bank step (Runtime.Stack.frame r st m) 1 =
      some (loop, Runtime.Stack.frame (moved r pa j used) st m) := by
  have cond : bcond .BNE ((moved r pa j used).get 15) ((moved r pa j used).get 25) = true := by
    change (r.get 23 + count used + (-5) != r.get 25) = true
    rw [limit,skip,show used + left + 4 = left-1+5+used by omega]
    have a : index (left-1+5+used) + count used + (-5) = index (left-1) := by
      unfold index count
      rw [BitVec.ofNat_add, ← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg,
        BitVec.add_sub_cancel, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    rw [a,bne_iff_ne]
    intro he
    have h := congrArg BitVec.toNat he
    simp [index] at h
    omega
  let u := (r.set 12 (count used)).set 14 (location pa j)
  have hu : u = r := by simp only [u, set_known r _ _ length, set_known r _ _ ptr]
  have a : applyWord (· + ·) (count used) (-1) = count (used+1) := by
    simp only [applyWord_eq, count, BitVec.ofNat_add, BitVec.neg_add, BitVec.sub_eq_add_neg]
    rfl
  have b : applyWord (· + ·) (location pa j) 1 = location pa (j+1) := by
    simp [applyWord_eq, location, BitVec.ofNat_add, BitVec.add_assoc]
  conv => lhs; rw [← hu]
  rw [one Blocks.nodeFind_at79]
  simp only [sites, Blocks.nodeFind_at79, basic, Option.getD_some, u]
  rw [Runtime.Stack.core (rv_pc% KA.nodeFind [80]) 15 (applyWord (· + ·) (r.get 23) (count used)),
      applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeFind [81]) 12 (applyWord (· + ·) (count used) (-1)), a,
      Runtime.Stack.core (rv_pc% KA.nodeFind [82]) 15 (applyWord (· + ·) (r.get 23 + count used) (-5)),
      applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeFind [83]) 14 (applyWord (· + ·) (location pa j) 1), b]
  change Early.run _ (Runtime.Stack.frame (moved u pa j used) st m) _ _ = _
  rw [hu, Runtime.Stack.branch .BNE 15 25 (-16) true loop cond]
  rfl

structure Read (r z : RegMap) (pa : PAddr) (j used : Nat) : Prop where
  ptr : z.get 14 = location pa j
  length : z.get 12 = count used
  nul : z.get 15 = 0
  kept : ∀ d : Reg, d ≠ 12 → d ≠ 14 → d ≠ 15 → z.get d = r.get d

theorem scanBytes {bank : RamBank} {dt : File} {pa : PAddr} (st : Bytes) (m : Memory)
    (file : ∀ j, j < dt.size → Runtime.Stack.ByteAt bank st m (location pa j) (Dtb.byte dt j))
    {r : RegMap} {j used left : Nat} {name : Fdt.Name}
    (ptr : r.get 14 = location pa j) (length : r.get 12 = count used)
    (limit : r.get 23 = index (used + left + 4)) (skip : r.get 25 = 0) (space : used + left < 2^64)
    (here : j + left ≤ dt.size) (key : Fdt.cstr dt j left = some name) :
    ∃ z, program.run bank loop (Runtime.Stack.frame r st m) (2 * name.length + 1) =
        some (found, Runtime.Stack.frame z st m) ∧ Read r z pa (j + name.length) (used + name.length) := by
  induction left generalizing r j used name with
  | zero => contradiction
  | succ k ih =>
    have x := file j (by omega)
    have h := load ptr x
    rw [Fdt.cstr] at key
    dsimp only at key
    split at key
    · rename_i he
      cases key
      have z : Dtb.byte dt j = 0 := by simp [Dtb.byte, beq_iff_eq.mp he]
      rw [z, ite_eq_left rfl] at h
      refine ⟨_, h, ptr, length, rfl, ?_⟩
      intro d _ _ hd
      simp only [RegMap.get, RegMap.set, ite_eq_right hd]
    · rename_i he
      obtain ⟨tail, kt, ht⟩ := Option.map_eq_some_iff.mp key
      subst name
      have nz : Dtb.byte dt j ≠ 0 := by
        have small : dt.byte j < 256 := by
          unfold MachCSL.Binary.File.byte
          split
          · exact Nat.mod_lt _ (by decide)
          decide
        intro hz
        have hf := congrArg BitVec.toNat hz
        simp [Dtb.byte, Nat.mod_eq_of_lt small] at hf
        exact he (beq_iff_eq.mpr hf)
      rw [ite_eq_right nz] at h
      have room : 1 < k + 1 := by
        cases k
        · contradiction
        omega
      let u := r.set 15 ((Dtb.byte dt j).setWidth 64)
      have tick := advance (bank := bank) (r := u) (st := st) (m := m)
        (pa := pa) (j := j) (used := used) (left := k + 1) ptr length limit skip space room
      let w := moved u pa j used
      have lim : w.get 23 = index (used + 1 + k + 4) := by
        rw [show used + 1 + k = used + (k+1) by omega]
        exact limit
      obtain ⟨z, done, post⟩ := ih (r := w) (j := j+1) (used := used+1) rfl rfl lim skip
        (by omega) (by omega) kt
      rw [List.length_cons, show 2 * (tail.length+1) + 1 = 1+1+(2*tail.length+1) by omega,
        show j + (tail.length+1) = j+1+tail.length by omega,
        show used + (tail.length+1) = used+1+tail.length by omega]
      refine ⟨z, Program.chain (Program.chain h tick) done, post.ptr, post.length, post.nul, ?_⟩
      intro d a b e
      rw [post.kept d a b e]
      simp only [w, moved, u, RegMap.get, RegMap.set, ite_eq_right a, ite_eq_right b, ite_eq_right e]

end M0.Runtime.Node.Descendant
