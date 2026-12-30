import M0.Runtime.Kspace.Pool.Search.Arithmetic

/-! The first probe goes directly to the pop code on a match. On a
miss the last bucket returns immediately, otherwise prepare a cursor
at the following count word. -/
namespace M0.Runtime.Kspace.Pool.Search
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow
open PadIntegral (literal load move branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure Start (s t : State) (base : PAddr) (req : Nat) : Prop extends Preserved s t where
  offsetReg : t.regs.get 13 = offset req
  bucket : t.regs.get 12 = base + offset req
  current : t.regs.get 18 = BitVec.ofNat 64 req

structure Cursor (s t : State) (base : PAddr) (n i : Nat) : Prop extends Preserved s t where
  left : t.regs.get 11 = delta n i
  ptr : t.regs.get 12 = countVA base i
  order : t.regs.get 14 = previous i

variable {s u : State} {p base : PAddr} {counts : Nat → PAddr} {bank : RamBank}
    {n req : Nat} {c : Code}

theorem nonempty (x : PAddr) : bcond .BNE x 0 = decide (x ≠ 0) := by
  rw [Bool.eq_iff_iff,bcond,bne_iff_ne,decide_eq_true_eq]

private def loaded (r : RegMap) (base x : PAddr) (n req : Nat) :=
  let r := (r.set 11 (previous n)).set 13 (offset req)
  ((r.set 12 (base + offset req)).set 11 x).set 18 (BitVec.ofNat 64 req)

theorem firstStep (link : Linked p n c) (h : Ready bank base counts req n s) :
    ∃ t, Early.run (entry p) s c.first bank =
      some ((if counts req ≠ 0 then foundPC p else p+0x19e),t) ∧ Start s t base req := by
  have lt := Arithmetic.order h.small link.small
  have count := h.read req (Nat.le_refl _) h.small
  have run : Early.run (entry p) s c.first bank =
      some ((if counts req ≠ 0 then foundPC p else p+0x19e),
        ⟨loaded s.regs base (counts req) n req,s.mem⟩) := by
    apply Instruction.link link.first
    unfold firstOps entry
    erw [literal (previous n) (Arithmetic.bounds link.small).1,
      branch false link.empty (by
        change bcond .BLTU (previous n) (s.regs.get 9) = false
        rw [h.order]; exact lt),
      Segment.shl (offset req) (by
        change s.regs.get 9 <<< 5 = _
        rw [h.order]; rfl),
      Segment.add (base + offset req) (by exact congrArg (· + offset req) h.pool),
      load (op := .ld) (x := counts req) count,
      move (BitVec.ofNat 64 req) (by exact h.order),
      branch _ link.found (by exact nonempty (counts req))]
    simp only [decide_eq_true_eq]
    rfl
  refine ⟨_,run,⟨rfl,?_⟩,rfl,rfl,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,d,_,e⟩ := hk
  simp only [loaded,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right d,ite_eq_right e]

theorem checkStep (link : Linked p n c) (h : Start s u base req) (lt : req < n) (bank : RamBank) :
    ∃ t, Early.run (p+0x19e) u c.check bank =
      some ((if req+1 = n then emptyPC p else p+0x1a6),t) ∧ Start s t base req := by
  have run : Early.run (p+0x19e) u c.check bank =
      some ((if req+1 = n then emptyPC p else p+0x1a6),u.set 11 (offset (n-1))) := by
    apply Instruction.link link.check
    unfold checkOps
    erw [literal (offset (n-1)) (Arithmetic.bounds link.small).2.1,
      branch (decide (req+1 = n)) link.empty (by
        change bcond .BEQ (u.regs.get 13) (offset (n-1)) = _
        rw [h.offsetReg]; exact Arithmetic.last lt link.small)]
    simp only [decide_eq_true_eq]
    rfl
  refine ⟨_,run,⟨h.mem,?_⟩,h.offsetReg,h.bucket,h.current⟩
  intro k hk
  refine Eq.trans ?_ (h.keeps k hk)
  have ne : k ≠ 11 := fun e => hk (by rw [e]; decide)
  simp only [State.set,RegMap.get,RegMap.set,ite_eq_right ne]

theorem setupStep (link : Linked p n c) (h : Ready bank base counts req n s)
    (start : Start s u base req) :
    ∃ t, Early.run (p+0x1a6) u c.setup bank = some (p+0x1b0,t) ∧ Cursor s t base n (req+1) := by
  have off : u.regs.get 13 + (-lastOff n).signExtend 64 = delta n (req+1) := by
    rw [start.offsetReg,(Arithmetic.bounds link.small).2.2,delta,Nat.add_sub_cancel,BitVec.sub_eq_add_neg]
  have ptr : u.regs.get 12 + 48 = countVA base (req+1) := by
    rw [start.bucket]; exact Arithmetic.base base (Nat.lt_of_lt_of_le h.small link.small)
  have order := (start.keeps 9 (by decide)).trans h.order
  let t := ((u.set 11 (delta n (req+1))).set 12 (countVA base (req+1))).set 14 (BitVec.ofNat 64 req)
  have run : Early.run (p+0x1a6) u c.setup bank = some (p+0x1b0,t) := by
    apply Instruction.link link.setup
    unfold setupOps
    erw [Steps.addi (delta n (req+1)) off,Steps.addi (countVA base (req+1)) (by exact ptr),
      move (BitVec.ofNat 64 req) (by exact order)]
    rfl
  refine ⟨_,run,⟨start.mem,?_⟩,rfl,rfl,rfl⟩
  intro k hk
  refine Eq.trans ?_ (start.keeps k hk)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,_,d,_⟩ := hk
  simp only [t,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right d]

end M0.Runtime.Kspace.Pool.Search
