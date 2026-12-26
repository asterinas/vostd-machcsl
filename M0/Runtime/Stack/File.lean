import M0.Runtime.Stack.Rules

namespace M0.Runtime.Stack
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
variable [w : Window]

omit w in
theorem ceiling [v : Window] : (@base v).toNat + (@size v) ≤ KA.stackTop.toNat := by
  have h : (BitVec.ofNat 64 v.depth).toNat = v.depth := by
    have := v.low
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hd : v.depth ≤ KA.stackTop.toNat := Nat.le_trans v.low (by decide)
  unfold base
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 v.depth).toNat ≤ KA.stackTop.toNat;rw [h];exact hd),h]
  exact Nat.le_trans (Nat.add_le_add_left v.bound _) (Nat.le_of_eq (Nat.sub_add_cancel hd))

theorem byteFile {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (st : Bytes) (m : Memory)
    (j : Nat) (hj : j < dt.size) :
    ByteAt i.config.ram st (Node.blob pa dt :: m) (Rust.linearVA pa + BitVec.ofNat 64 j) (Dtb.byte dt j) := by
  let va := Rust.linearVA pa + BitVec.ofNat 64 j
  have hv : va.toNat = 0xffff800000000000 + pa.toNat + j := by
    simp [va, Rust.linearVA]
    omega
  have hp : (physical va).toNat = pa.toNat + j := by
    rw [physical, ite_eq_right (by omega), physLinear]
    simp [hv]
    omega
  have hr : i.config.ram.contains i.config.dtb dt.size := i.supported.valid.reserved.2.2
  rw [i.address] at hr
  have valid : i.config.ram.contains (physical va) 1 := by
    unfold RamBank.contains at *
    omega
  have good : legal va 1 i.config.ram = true := by
    simp only [legal, Early.mapped, ite_eq_right (show ¬ 0xffffffff80200000 ≤ va.toNat by omega),
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.mod_one]
    exact ⟨⟨⟨⟨by omega, by omega⟩, True.intro⟩, True.intro⟩, valid⟩
  have low : Stack.base.toNat + Stack.size ≤ localBank.limit := (@bounds w).2.2.2.2.2.1
  have off : ¬ (Span.mk Stack.base Stack.size st).covers (physical va) 1 = true := by
    simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have on : (Node.blob pa dt).covers (physical va) 1 = true := by
    change (decide (pa.toNat ≤ (physical va).toNat) &&
      decide ((physical va).toNat + 1 ≤ pa.toNat + dt.size)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have index : (Node.blob pa dt).offset (physical va) = j := by
    simp [Span.offset, Node.blob, hp]
  refine ⟨good, ?_⟩
  change access (physical va) 1 none _ = _
  rw [access, ite_eq_right off, access, ite_eq_left on, Option.map_some, Span.read, index]
  simp [Node.blob, Span.set, Early.read]

end M0.Runtime.Stack
