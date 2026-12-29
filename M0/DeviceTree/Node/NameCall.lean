import M0.DeviceTree.Node.Lookup

/-! Reach the UTF-8 validator with an arbitrary property name, an
arbitrary aligned caller stack and the live descriptor. The block count
depends only on the length of the NUL-terminated key. -/

namespace M0.Runtime.Node.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536

section
variable [win : Runtime.Stack.Window]

def utfRegs (r : RegMap) (sp n : Nat) :=
  let r := (r.set 12 (index n)).set 10 (Runtime.Stack.addr (sp-32))
  (r.set 1 ((rv_pc% KA.strAtOffset [31]) + 0x5000)).set 1 (rv_pc% KA.strAtOffset [33])

theorem call (bank : RamBank) (r : RegMap) (st : Bytes) (m : Memory) (sp n : Nat)
    (stack : r.get 2 = Runtime.Stack.addr (sp-32)) (len : r.get 12 = count n) :
    program.run bank found (Runtime.Stack.frame r st m) 1 =
      some (KA.fromUtf8, Runtime.Stack.frame (utfRegs r sp n) st m) := by
  let u := (r.set 2 (Runtime.Stack.addr (sp-32))).set 12 (count n)
  have hu : u = r := by simp only [u, set_known r _ _ stack, set_known r _ _ len]
  have pos : applyWord (· - ·) 0 (count n) = index n := by
    simp [applyWord_eq, count, index]
  conv => lhs; rw [← hu]
  rw [one Blocks.strAtOffset_at29]
  simp only [sites, Blocks.strAtOffset_at29, basic, Option.getD_some, u]
  rw [Runtime.Stack.core (rv_pc% KA.strAtOffset [30]) 12 (applyWord (· - ·) 0 (count n)), pos,
      Runtime.Stack.core (rv_pc% KA.strAtOffset [31]) 10 (applyWord (· + ·) 0 (Runtime.Stack.addr (sp-32))),
      show applyWord (· + ·) 0 (Runtime.Stack.addr (sp-32)) = Runtime.Stack.addr (sp-32) by simp [applyWord_eq]]
  change Early.run _ (Runtime.Stack.frame ((u.set 12 _).set 10 _) st m) _ _ = _
  rw [hu]
  rfl

structure Called (r t : RegMap) (sp : Nat) (ptr : PAddr) (n : Nat) : Prop where
  ra : t.get 1 = (rv_pc% KA.strAtOffset [33])
  stack : t.get 2 = Runtime.Stack.addr (sp-32)
  out : t.get 10 = Runtime.Stack.addr (sp-32)
  name : t.get 11 = ptr
  len : t.get 12 = index n
  kept : ∀ d : Reg, d ≠ 1 → d ≠ 2 → (d.toNat < 10 ∨ 17 < d.toNat) → t.get d = r.get d

theorem atUtf (c : Runtime.Stack.Context) (r : RegMap) (st : Bytes) (m : Memory) {pa : PAddr} {dt : File}
    {sp off : Nat} (aligned : sp % 8 = 0) (low : 32 ≤ sp) (high : sp ≤ Runtime.Stack.size)
    (a : Args r sp off) (data : Record c.bank (⟨Runtime.Stack.base, Runtime.Stack.size, saved r st sp⟩ :: m) pa dt)
    (file : ∀ j, j < dt.size → Runtime.Stack.ByteAt c.bank (saved r st sp) m (location pa j) (Dtb.byte dt j))
    (endOk : Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size) (small : dt.size < 2^64)
    (inside : off < Fdt.word dt 32) {key : Fdt.Name}
    (valid : Fdt.cstr dt (Fdt.word dt 12 + off) (Fdt.word dt 32 - off) = some key) :
    ∃ t, program.run c.bank KA.strAtOffset (Runtime.Stack.frame r st m) (6 + 2 * key.length) =
        some (KA.fromUtf8, Runtime.Stack.frame t (saved r st sp) m) ∧
      Called r t sp (location pa (Fdt.word dt 12 + off)) key.length := by
  have h := lookup c r st m aligned low high a data endOk small inside
  let u := startRegs r sp off pa dt
  obtain ⟨z, scan, post⟩ := scanBytes (saved r st sp) m file (r := u)
    (j := Fdt.word dt 12 + off) (used := 0) (left := Fdt.word dt 32 - off)
    rfl rfl (by rw [Nat.zero_add]; rfl) (by omega) (by omega) valid
  rw [Nat.zero_add] at post
  have sz : z.get 2 = Runtime.Stack.addr (sp-32) := post.kept 2 (by decide) (by decide) (by decide)
  have nm : z.get 11 = location pa (Fdt.word dt 12 + off) := post.kept 11 (by decide) (by decide) (by decide)
  have last := call c.bank z (saved r st sp) m sp key.length sz post.length
  rw [show 6 + 2 * key.length = 4 + (2 * key.length + 1) + 1 by omega]
  refine ⟨_, Program.chain (Program.chain h scan) last, rfl, sz, rfl, nm, rfl, ?_⟩
  intro d a b own
  have neq (n : Nat) (lo : 10 ≤ n) (hi : n ≤ 17) : d ≠ BitVec.ofNat 5 n := by
    intro he
    subst d
    simp at own
    omega
  have n10 : d ≠ 10 := neq 10 (by decide) (by decide)
  have n11 : d ≠ 11 := neq 11 (by decide) (by decide)
  have n12 : d ≠ 12 := neq 12 (by decide) (by decide)
  have n13 : d ≠ 13 := neq 13 (by decide) (by decide)
  have n14 : d ≠ 14 := neq 14 (by decide) (by decide)
  have n15 : d ≠ 15 := neq 15 (by decide) (by decide)
  have n16 : d ≠ 16 := neq 16 (by decide) (by decide)
  have n17 : d ≠ 17 := neq 17 (by decide) (by decide)
  refine Eq.trans (b := z.get d) ?_ ?_
  · simp only [utfRegs, RegMap.get, RegMap.set, ite_eq_right a, ite_eq_right n10, ite_eq_right n12]
  rw [post.kept d n12 n13 n14]
  simp only [u, startRegs, offsetRegs, loaded, pushed, args, RegMap.get, RegMap.set,
    ite_eq_right b, ite_eq_right n10, ite_eq_right n11, ite_eq_right n12, ite_eq_right n13,
    ite_eq_right n14, ite_eq_right n15, ite_eq_right n16, ite_eq_right n17]
end

end M0.Runtime.Node.Name
