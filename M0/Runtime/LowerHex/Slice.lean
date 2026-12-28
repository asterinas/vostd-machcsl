import M0.Runtime.LowerHex.Spec
import M0.Runtime.WriteStr.Spec

/-! Convert the output of the digit loop to the byte-slice precondition
of the writer. The call site still has to prove dispatch and preservation
of the bytes across padding. -/
namespace M0.Runtime.LowerHex
open MachCSL M0.Early M0.Mapped M0.Runtime.Format.Console

set_option maxHeartbeats 2300000

variable {l : Layout} {b : Buffer} {bank : RamBank} {m : Memory} {ds : List Byte}
    {r q : RegMap} {x : PAddr}

private theorem dec (a : PAddr) (n : Nat) :
    a + 24 - BitVec.ofNat 64 (n+1) = a + 23 - BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_comm (BitVec.ofNat 64 n),← BitVec.sub_sub]
  have eq : a + 24 - BitVec.ofNat 64 1 = a + 23 := by
    rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc]
    rfl
  rw [eq]

private theorem fromRight {P : List Byte → Prop} (ds : List Byte)
    (nil : P []) (snoc : ∀ xs d, P xs → P (xs ++ [d])) : P ds := by
  rw [← List.reverse_reverse ds]
  induction ds.reverse with
  | nil => exact nil
  | cons d xs ih => rw [List.reverse_cons]; exact snoc _ d ih

private theorem sequence (ds : List Byte) (size : ds.length ≤ 16)
    (atByte : ∀ (i : Nat) (h : i < ds.length), legal (b.cursor i) 1 bank = true ∧
      Report.Word m (physical (b.cursor i)) 1 ds[i]) :
    readable bank m (b.sp+24) (b.sp+24-BitVec.ofNat 64 ds.length) ds.reverse := by
  induction ds using fromRight with
  | nil => simp [readable]
  | snoc xs d ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at size atByte ⊢
    have first := atByte xs.length (by omega)
    simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero] at first
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,dec]
    have succ : b.cursor xs.length + 1 = b.sp+24-BitVec.ofNat 64 xs.length := by
      rw [Buffer.cursor,← dec,BitVec.ofNat_add,← BitVec.sub_sub]
      exact BitVec.sub_add_cancel _ _
    have ne : b.cursor xs.length ≠ b.sp+24 := by
      rw [Buffer.cursor,← dec]
      have nz : BitVec.ofNat 64 (xs.length+1) ≠ 0 := by
        intro eq
        have e := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat] at e
        change _ = 0 at e
        omega
      intro eq
      have e := BitVec.sub_eq_iff_eq_add.mp eq
      apply nz
      apply (BitVec.add_right_inj (b.sp+24)).mp
      exact e.symm.trans (BitVec.add_zero _).symm
    refine ⟨ne,first.1,first.2,?_⟩
    unfold Buffer.cursor at succ
    rw [succ]
    apply ih (by omega)
    intro i hi
    have elem := atByte i (by omega)
    rw [List.getElem_append_left hi] at elem
    exact elem

/-- The entire suffix is readable in display order, starting at a4. -/
theorem Output.readable (out : Output l b r x q ds) (h : BufferValid b bank) (st : Bytes) :
    Format.Console.readable bank (b.mem (deposit st b.top ds) m) (b.sp+24) (q.get 14)
      ds.reverse := by
  rw [out.dataPtr]
  apply sequence ds out.bounds
  intro i hi
  obtain ⟨ok,pos⟩ := h.stack ⟨i,Nat.lt_of_lt_of_le hi out.bounds⟩
  change (physical (b.cursor i)).toNat = b.base.toNat + (b.top - 1 - i) at pos
  let s : Span := ⟨b.base,b.size,deposit st b.top ds⟩
  have room := h.room
  have fits := h.fits
  have hit : s.covers (physical (b.cursor i)) 1 = true := by
    simp only [s,Span.covers,Bool.and_eq_true,decide_eq_true_eq,pos]
    omega
  refine ⟨ok,(Allocation.head_word hit).mpr ?_⟩
  simp only [s,Span.read,Span.offset,pos,Nat.add_sub_cancel_left,Early.read,Nat.add_zero]
  rw [digit st ds (Nat.le_trans out.bounds room) hi]
  simp

/-- Any caller that forwards the data pointer and length unchanged can
apply the writer contract to these bytes. -/
theorem Output.writer (out : Output l b r x q ds) (h : BufferValid b bank) (st : Bytes)
    {u : RegMap} (ptr : u.get 11 = q.get 14) (len : u.get 12 = q.get 15) :
    WriteStr.Args bank (b.mem (deposit st b.top ds) m) u ds.reverse := by
  constructor
  · rw [len,out.dataLen,BitVec.toNat_ofNat,List.length_reverse]
    have := out.bounds
    omega
  · unfold WriteStr.limit
    rw [ptr,len,out.dataLen,BitVec.add_comm]
    have stop : q.get 14 + BitVec.ofNat 64 ds.length = b.sp+24 := by
      rw [out.dataPtr,BitVec.sub_add_cancel]
    rw [stop]
    exact out.readable h st

end M0.Runtime.LowerHex
