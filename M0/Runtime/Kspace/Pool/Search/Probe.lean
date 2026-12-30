import M0.Runtime.Kspace.Pool.Search.Begin

/-! Later probes increment the count address by one 32-byte list.
The BGEU on the success path checks the preceding order against the
second-to-last bucket before the pop code is entered. -/
namespace M0.Runtime.Kspace.Pool.Search
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow
open PadIntegral (literal branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s u : State} {p base : PAddr} {counts : Nat → PAddr} {bank : RamBank}
    {n req i : Nat} {c : Code}

theorem probeStep (link : Linked p n c) (h : Ready bank base counts req n s)
    (cur : Cursor s u base n i) (lo : req ≤ i) (hi : i < n) :
    ∃ t, Early.run (p+0x1b0) u c.probe bank =
      some ((if counts i ≠ 0 then p+0x1e2 else p+0x1b4),t) ∧ Cursor s t base n i := by
  have cell : PadIntegral.Read bank u.mem (countVA base i) 8 (counts i) := by
    rw [cur.mem]; exact h.read i lo hi
  have run : Early.run (p+0x1b0) u c.probe bank =
      some ((if counts i ≠ 0 then p+0x1e2 else p+0x1b4),u.set 13 (counts i)) := by
    apply Instruction.link link.probe
    unfold probeOps
    erw [Segment.deref cell cur.ptr,branch _ link.accept (by exact nonempty (counts i))]
    simp only [decide_eq_true_eq]
    rfl
  refine ⟨_,run,⟨cur.mem,?_⟩,cur.left,cur.ptr,cur.order⟩
  intro k hk
  refine Eq.trans ?_ (cur.keeps k hk)
  have ne : k ≠ 13 := fun e => hk (by rw [e]; decide)
  simp only [State.set,RegMap.get,RegMap.set,ite_eq_right ne]

theorem advanceStep (link : Linked p n c) (cur : Cursor s u base n i)
    (lo : 0 < i) (hi : i < n) (bank : RamBank) :
    ∃ t, Early.run (p+0x1b4) u c.advance bank =
      some ((if i+1 < n then p+0x1b0 else emptyPC p),t) ∧ Cursor s t base n (i+1) := by
  have cap := Nat.lt_of_lt_of_le hi link.small
  have left : u.regs.get 11 + 32 = delta n (i+1) := by
    rw [cur.left]; exact Arithmetic.displacement lo cap n
  have ptr : u.regs.get 12 + 32 = countVA base (i+1) := by
    rw [cur.ptr]; exact Arithmetic.pointer base cap
  have order : u.regs.get 14 + 1 = previous (i+1) := by
    rw [cur.order]; exact Arithmetic.increment lo cap
  let t := ((u.set 11 (delta n (i+1))).set 12 (countVA base (i+1))).set 14 (previous (i+1))
  have run : Early.run (p+0x1b4) u c.advance bank =
      some ((if i+1 < n then p+0x1b0 else emptyPC p),t) := by
    apply Instruction.link link.advance
    unfold advanceOps
    erw [Steps.addi (delta n (i+1)) (by exact left),
      Steps.addi (countVA base (i+1)) (by exact ptr),Steps.addi (previous (i+1)) (by exact order),
      branch (decide (i+1 < n)) link.loop (by exact Arithmetic.running hi link.small)]
    simp only [decide_eq_true_eq]
    rfl
  refine ⟨_,run,⟨cur.mem,?_⟩,rfl,rfl,rfl⟩
  intro k hk
  refine Eq.trans ?_ (cur.keeps k hk)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,_,d,_⟩ := hk
  simp only [t,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right d]

theorem acceptStep (link : Linked p n c) (accept : Accept p c req n i)
    (cur : Cursor s u base n i) (lo : req < i) (hi : i < n) (bank : RamBank) :
    ∃ t, Early.run (p+0x1e2) u c.accept bank = some (foundPC p,t) ∧ Post n i s t := by
  have pos : 0 < i := by omega
  have cmp : bcond .BGEU (previous (n-1)) (u.regs.get 14) = true := by
    rw [cur.order]; exact Arithmetic.pass pos hi link.small
  have order : u.regs.get 14 + 1 = BitVec.ofNat 64 i := by
    rw [cur.order]; exact Arithmetic.increment pos (Nat.lt_of_lt_of_le hi link.small)
  let t := (u.set 11 (previous (n-1))).set 18 (BitVec.ofNat 64 i)
  have run : Early.run (p+0x1e2) u c.accept bank = some (foundPC p,t) := by
    apply Instruction.link (accept lo hi)
    unfold acceptOps
    have cap : n-1 ≤ 32 := Nat.le_trans (Nat.sub_le ..) link.small
    erw [literal (previous (n-1)) (Arithmetic.bounds cap).1,
      Steps.addi (BitVec.ofNat 64 i) (by exact order),branch true link.found (by exact cmp)]
    rfl
  refine ⟨_,run,⟨cur.mem,?_⟩,fun _ => rfl⟩
  intro k hk
  refine Eq.trans ?_ (cur.keeps k hk)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,_,_,_,b⟩ := hk
  simp only [t,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b]

end M0.Runtime.Kspace.Pool.Search
