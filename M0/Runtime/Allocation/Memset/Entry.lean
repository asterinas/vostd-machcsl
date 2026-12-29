import M0.Runtime.Allocation.Memset.Trace

/-! Length and alignment dispatch for the doubleword store loop. -/
namespace M0.Runtime.Allocation.Memset
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

namespace Entry

def aligned (x : PAddr) (r : RegMap) :=
  (((r.set 13 16).set 13 (0 - direct x)).set 13 0).set 14 (direct x)

def rounded (a : PAddr) (n : Nat) (r : RegMap) :=
  ((r.set 12 (BitVec.ofNat 64 n)).set 13 (BitVec.ofNat 64 n)).set 13 (stop a n)

def spread (r : RegMap) :=
  let s := (((r.set 15 0x10101000).set 15 0x101010000).set 16 0).set 15 0x101010100
  ((s.set 15 0).set 16 0).set 15 0

def prepared (a : PAddr) (n : Nat) (r : RegMap) := spread (rounded a n (aligned a r))

variable {bank : RamBank} {a ra : PAddr} {n : Nat} {r : RegMap}

theorem length (p : Region bank a n) (h : Args r a ra n) (m : Memory) :
    program.step bank fillStart ⟨r,m⟩ = some ((rv_pc% KA.memset [2]), ⟨r.set 13 16,m⟩) := by
  have eq : program.step bank fillStart ⟨r,m⟩ =
    (Act.run (rv_pc% KA.memset [1]) (rv_pc% KA.memset [2]) ⟨r.set 13 16,m⟩
      (.core (.simple (.branch .BLTU 12 13 0x5a))) bank).bind (suffixRun memset_at0 2 bank) := by
    kernel_rfl
  have ok : bcond .BLTU ((r.set 13 16).get 12) ((r.set 13 16).get 13) = false := by
    change decide ((r.get 12).toNat < 16) = false
    rw [h.len, p.length]
    have := p.minimum
    exact decide_eq_false (by omega)
  rw [eq, branch (pc := rv_pc% KA.memset [1]) (k := 0x5a) ok]
  rfl

theorem align (p : Region bank a n) (h : Args r a ra n) (m : Memory) :
    program.step bank (rv_pc% KA.memset [2]) ⟨r.set 13 16,m⟩ =
      some ((rv_pc% KA.memset [12]), ⟨aligned a r,m⟩) := by
  let neg := applyWord (· - ·) 0 (r.get 10)
  let bits := applyWord (· &&& ·) neg 7
  let addr := applyWord (· + ·) (r.get 10) bits
  have eq : program.step bank (rv_pc% KA.memset [2]) ⟨r.set 13 16,m⟩ =
      (Act.run (rv_pc% KA.memset [5]) (rv_pc% KA.memset [6])
        ⟨((((r.set 13 16).set 13 neg).set 13 bits).set 14 addr),m⟩
        (.core (.simple (.branch .BGEU 10 14 0x12))) bank).bind (suffixRun memset_at2 4 bank) := by
    unfold addr bits neg
    kernel_rfl
  have hz : bits = 0 := by
    unfold bits neg
    rw [applyWord_eq, applyWord_eq, h.target]
    exact Copy.negBits p.directAligned
  have he : addr = direct a := by
    unfold addr
    rw [applyWord_eq,hz,h.target]
    exact BitVec.add_zero _
  rw [he,hz] at eq
  unfold neg at eq
  rw [applyWord_eq,h.target] at eq
  have taken : Act.run (rv_pc% KA.memset [5]) (rv_pc% KA.memset [6])
      ⟨aligned a r,m⟩ (.core (.simple (.branch .BGEU 10 14 0x12))) bank =
      some ((rv_pc% KA.memset [12]), ⟨aligned a r,m⟩) := by
    simp only [Act.run, Action.compute, computeSimple]
    rw [ite_eq_left (by decide +kernel), withWord_eq, withWord_eq]
    have test : bcond .BGEU ((aligned a r).get 10) ((aligned a r).get 14) = true := by
      change (!(r.get 10).ult (direct a)) = true
      rw [h.target]
      simp [BitVec.ult]
    rw [test]
    rfl
  unfold aligned at taken
  rw [taken] at eq
  exact eq

theorem prepare (p : Region bank a n)
    (h : Args r a ra n) (m : Memory) :
    program.step bank (rv_pc% KA.memset [12]) ⟨aligned a r,m⟩ =
      some ((rv_pc% KA.memset [16]), ⟨rounded a n (aligned a r),m⟩) := by
  let v := aligned a r
  let len := applyWord (· - ·) (r.get 12) 0#64
  let bytes := applyWord (· &&& ·) len 0xfffffffffffffff8
  let endpoint := applyWord (· + ·) bytes (direct a)
  have eq : program.step bank (rv_pc% KA.memset [12]) ⟨v,m⟩ =
      (Act.run (rv_pc% KA.memset [15]) (rv_pc% KA.memset [16])
        ⟨((v.set 12 len).set 13 bytes).set 13 endpoint,m⟩
        (.core (.simple (.branch .BGEU 14 13 0x26))) bank).bind (suffixRun memset_at12 4 bank) := by
    unfold endpoint bytes len v
    kernel_rfl
  have el : len = BitVec.ofNat 64 n := by unfold len; rw [applyWord_eq, BitVec.sub_zero, h.len]
  have eb : bytes = BitVec.ofNat 64 n := by unfold bytes; rw [applyWord_eq, el, Copy.highBits p.lowBits]
  have ee : endpoint = stop a n := by unfold endpoint; rw [applyWord_eq, eb, p.end_eq]
  rw [el, eb, ee] at eq
  have ok : bcond .BGEU ((rounded a n v).get 14) ((rounded a n v).get 13) = false := by
    change (!(direct a).ult (stop a n)) = false
    have lt := p.beforeEnd (i := 0) (Nat.zero_le _)
    have hn : 0 < n/8 := by have := p.minimum; omega
    rw [show wordAt (direct a) 0 = direct a by simp [wordAt], decide_eq_true hn] at lt
    rw [lt]
    rfl
  unfold rounded at ok
  rw [eq, branch (pc := rv_pc% KA.memset [15]) (k := 0x26) ok]
  rfl

theorem fillWord (h : Args r a ra n) (m : Memory) :
    program.step bank (rv_pc% KA.memset [16]) ⟨rounded a n (aligned a r),m⟩ =
      some (loopPC, ⟨prepared a n r,m⟩) := by
  have eq : program.step bank (rv_pc% KA.memset [16]) ⟨rounded a n (aligned a (r.set 11 0)),m⟩ =
      some (loopPC, ⟨prepared a n (r.set 11 0),m⟩) := by kernel_rfl
  rw [set_known _ _ _ h.zero] at eq
  exact eq

theorem run (p : Region bank a n) (h : Args r a ra n) (m : Memory) :
    Trace bank fillStart ⟨r,m⟩ 4 loopPC ⟨prepared a n r,m⟩ ∧
      Registers a n 0 (prepared a n r) ∧ Preserves r (prepared a n r) := by
  refine ⟨.append (.step .length (length p h m)) (.append (.step .align (align p h m))
    (.append (.step .prepare (prepare p h m)) (.step .spread (fillWord h m)))),
    ⟨rfl,rfl,?_,rfl⟩,?_⟩
  · change direct a = wordAt (direct a) 0
    simp [wordAt]
  intro i hi
  have ne (k : Reg) (hk : 12 ≤ k.toNat ∧ k.toNat ≤ 16) : i ≠ k := by
    change i.toNat < 12 ∨ 16 < i.toNat at hi
    intro eq
    subst i
    omega
  simp only [prepared,spread,rounded,aligned,RegMap.get,RegMap.set,
    ite_eq_right (ne 12 (by decide)),ite_eq_right (ne 13 (by decide)),
    ite_eq_right (ne 14 (by decide)),ite_eq_right (ne 15 (by decide)),
    ite_eq_right (ne 16 (by decide))]

end Entry
end M0.Runtime.Allocation.Memset
