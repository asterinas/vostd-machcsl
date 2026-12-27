import M0.Layout.Reference
import M0.Runtime.Early.EarlySequence
import M0.Memory.Copy.Step

/-! A straight-line stack prologue. The frame base, previous registers,
bytes, code address and the number of saved registers are parameters.
Both compressed and uncompressed instructions may occur. -/
namespace M0.Mapped.Prologue
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

structure Save (n : Nat) where
  row : Row
  reg : Reg
  offset : Nat
  decoded : row.op.ast = (Store.sd.ast 2 reg (BitVec.ofNat 12 offset))
  immediate : BitVec.signExtend 64 (BitVec.ofNat 12 offset) = BitVec.ofNat 64 offset
  aligned : offset % 8 = 0
  bound : offset + 8 ≤ n

def save (n : Nat) (i : Row) (reg : Reg) (off : Nat)
    (he : i.op.ast = Store.sd.ast 2 reg (BitVec.ofNat 12 off) := by rfl)
    (hi : BitVec.signExtend 64 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by decide)
    (ha : off % 8 = 0 := by decide) (hb : off + 8 ≤ n := by decide) : Save n :=
  ⟨i,reg,off,he,hi,ha,hb⟩

structure Frame (n : Nat) where
  adjust : Row
  saves : List (Save n)
  decoded : adjust.op.ast = .ITYPE (BitVec.ofNat 12 (4096 - n), .Regidx 2, .Regidx 2, .ADDI)
  immediate : BitVec.signExtend 64 (BitVec.ofNat 12 (4096 - n)) = -BitVec.ofNat 64 n

variable {n : Nat}

def put (r : RegMap) (xs : Bytes) (op : Save n) :=
  write xs op.offset 8 (r.get op.reg)

def saveRows (pc : Addr) : List (Save n) → Switch.Code
  | [] => []
  | op :: more => (pc,op.row) :: saveRows (op.row.npc pc) more

def endPC (pc : Addr) : List (Save n) → Addr
  | [] => pc
  | op :: more => endPC (op.row.npc pc) more

def Frame.rows (f : Frame n) (pc : Addr) :=
  (pc,f.adjust) :: saveRows (f.adjust.npc pc) f.saves

def Frame.exitPC (f : Frame n) (pc : Addr) := endPC (f.adjust.npc pc) f.saves

def Frame.saved (f : Frame n) (r : RegMap) (d : Addr) (xs : Bytes) :=
  f.saves.foldl (put (r.set 2 d)) xs

def readable (rows : Switch.Code) : Bool := rows.all fun p => decide (fetchOK p.1)

private theorem valid {d : Addr} (hd : Copy.Range d n) (op : Save n) :
    let a := d + BitVec.ofNat 64 op.offset
    let s := Span.mk (phys d) n (fun _ => 0)
    legal a 8 = true ∧ s.covers (physical a) 8 = true ∧ s.offset (physical a) = op.offset := by
  obtain ⟨ha,hl,hu⟩ := hd
  have ho := op.bound
  have hm := op.aligned
  have he : (d + BitVec.ofNat 64 op.offset).toNat = d.toNat + op.offset := by simp; omega
  have hh : 0xffffffff80200000 ≤ (d + BitVec.ofNat 64 op.offset).toNat := by omega
  simp only [legal, mapped, physical, hh, ite_true]
  simp only [Span.covers, Span.offset, phys, RamBank.contains, RamBank.limit,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_sub, he]
  simp; omega

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
include hc

theorem one (r : RegMap) (d pc : Addr) (xs : Bytes) (op : Save n)
    (hd : Copy.Range d n) (hs : r.get 2 = d) (hp : fetchOK pc) :
    path (GF := GF) cpu c pc iprop(gprFile cpu r ∗ block (phys d) n xs)
      [(pc,op.row)] (op.row.npc pc)
      iprop(gprFile cpu r ∗ block (phys d) n (put r xs op)) := by
  let i := site pc (.store .sd 2 op.reg (BitVec.ofNat 12 op.offset)) op.row op.decoded hp
  have hv := valid hd op
  have he : Early.run pc ⟨r,[⟨phys d,n,xs⟩]⟩ [i] =
      some (op.row.npc pc, ⟨r,[⟨phys d,n,put r xs op⟩]⟩) := by
    refine (run_store .sd 2 op.reg (BitVec.ofNat 12 op.offset)
      (d + BitVec.ofNat 64 op.offset) (op.row.npc pc) op.offset (by rfl) (by rfl) (by rfl)
      (by rw [effective, hs, op.immediate]) hv.1 hv.2.1 hv.2.2).trans ?_
    rfl
  refine (Early.run_path cpu c hc _ _ _ _ _ he).consequence ?_ ?_
  · simp only [State.own, owns, Span.own]
    iintro ⟨Hr,Hs⟩; iframe Hr Hs
  · simp only [State.own, owns, Span.own]
    iintro ⟨Hr,Hs,_⟩; iframe Hr Hs

theorem saveAll (r : RegMap) (d pc : Addr) (xs : Bytes) (ops : List (Save n))
    (hd : Copy.Range d n) (hs : r.get 2 = d) (hp : readable (saveRows pc ops) = true) :
    path (GF := GF) cpu c pc iprop(gprFile cpu r ∗ block (phys d) n xs)
      (saveRows pc ops) (endPC pc ops)
      iprop(gprFile cpu r ∗ block (phys d) n (ops.foldl (put r) xs)) := by
  induction ops generalizing pc xs with
  | nil => exact done cpu _ _ _
  | cons op ops ih =>
    simp only [saveRows, readable, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact (one cpu hc r d pc xs op hd hs hp.1).append (ih _ _ hp.2)

theorem enter (f : Frame n) (r : RegMap) (d pc : Addr) (xs : Bytes)
    (hd : Copy.Range d n) (hs : r.get 2 = d + BitVec.ofNat 64 n)
    (hp : readable (f.rows pc) = true) :
    path (GF := GF) cpu c pc iprop(gprFile cpu r ∗ block (phys d) n xs)
      (f.rows pc) (f.exitPC pc)
      iprop(gprFile cpu (r.set 2 d) ∗ block (phys d) n (f.saved r d xs)) := by
  simp only [Frame.rows, readable, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
  have h := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c pc (f.adjust.npc pc)
    (BitVec.ofNat 12 (4096 - n)) 2 2 (by decide) r
  rw [hs, f.immediate, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel] at h
  unfold Frame.rows
  refine step hc ?_ (saveAll cpu hc (r.set 2 d) d _ xs f.saves hd rfl hp.2) hp.1
  rw [f.decoded]
  exact (h.frame _).frameL _

end M0.Mapped.Prologue
