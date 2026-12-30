import M0.Runtime.Metadata.Borrow.Finish.Proof

/-! Compressed restore sequences parameterized by the registers,
stack offsets and frame size. The actual decoded rows check all loads,
the stack adjustment and the return to the saved address. -/
namespace M0.Runtime.Metadata.Callee.Epilogue
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

def ops (size : BitVec 12) (slots : Saves) (pc : PAddr) : List Instruction :=
  let p := pc + BitVec.ofNat 64 (slots.length * 2)
  Finish.loads pc slots ++
    [⟨p,p+2,.core (.simple (.addi 2 2 size))⟩,⟨p+2,p+4,.core (.jalr 0 1 0)⟩]

def result (slots : Saves) (r q : RegMap) := (Finish.restored r q slots).set 2 (r.get 2)

theorem read (r q : RegMap) (slots : Saves) (k : Reg) :
    (Finish.restored r q slots).get k =
      if k ∈ slots.map Prod.fst then r.get k else q.get k := by
  induction slots generalizing q with
  | nil => simp [Finish.restored]
  | cons c cs ih =>
    obtain ⟨d,off⟩ := c
    rw [Finish.restored,ih]
    by_cases same : k = d
    · subst d
      have eq : (q.set k (r.get k)).get k = r.get k := by
        by_cases zero : k = 0
        · subst k; rfl
        rw [RegMap.get_ne _ _ zero,RegMap.set_same]
      simp [eq]
    have eq : (q.set d (r.get d)).get k = q.get k := by
      simp only [RegMap.get,RegMap.set,ite_eq_right same]
    simp [same,eq]

theorem regs (r q : RegMap) (slots : Saves) (k : Reg) :
    (result slots r q).get k = if k = 2 ∨ k ∈ slots.map Prod.fst then r.get k else q.get k := by
  by_cases eq : k = 2
  · subst k; rw [ite_eq_left (Or.inl rfl)]; rfl
  have same : (result slots r q).get k = (Finish.restored r q slots).get k := by
    simp only [result,RegMap.get,RegMap.set,ite_eq_right eq]
  rw [same,read]
  simp only [eq,false_or]

theorem run {r q : RegMap} {m : Memory} {pc ra : PAddr} {sites : List Site}
    {size : BitVec 12} {slots : Saves} (decoded : sites.map Site.instruction = ops size slots pc)
    (saved : ∀ c ∈ slots, Read imageBank m (q.get 2 + c.2.signExtend 64) 8 (r.get c.1))
    (ptr : q.get 2 + size.signExtend 64 = r.get 2) (ret : jumpPc (r.get 1) = ra)
    (valid : ∀ c ∈ slots, c.1 ≠ 0 ∧ c.1 ≠ 2 := by decide +kernel)
    (link : 1 ∈ slots.map Prod.fst := by decide +kernel) :
    Early.run pc ⟨q,m⟩ sites imageBank = some (ra,⟨result slots r q,m⟩) := by
  have stable : (2 : Reg) ∉ slots.map Prod.fst := by
    intro mem
    obtain ⟨c,hit,eq⟩ := List.mem_map.mp mem
    exact (valid c hit).2 eq
  have base : (Finish.restored r q slots).get 2 + size.signExtend 64 = r.get 2 := by
    rw [read,ite_eq_right stable,ptr]
  have target : jumpPc ((result slots r q).get 1) = ra := by
    rw [regs,ite_eq_left (Or.inr link),ret]
  apply Instruction.link decoded
  unfold ops
  erw [Finish.popAt 2 (r := r) valid saved,PadIntegral.adjust (r.get 2) base,
    PadIntegral.jump (dest := ra) (by exact target)]
  rfl

end M0.Runtime.Metadata.Callee.Epilogue
