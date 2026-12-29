import M0.Runtime.Metadata.Scan.Model
import M0.Runtime.Metadata.Borrow.Slot.Proof
import M0.Runtime.Metadata.Borrow.Captured.Supply

/-! The two consumed cursor intervals may be partial or exhausted.
The high interval may also be absent. Every nonempty piece selected
after excluding the descriptor allocation is a span of whole frames
within the physical range described by the metadata array. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL Pools FrameMeta Allocation Borrow
open M0.Regions.Normalize (layoutFor)

set_option maxHeartbeats 650000

structure Bounds (b : BootConfig) (x : Interval) : Prop where
  lower : trackedStart b ≤ x.lo
  upper : x.hi ≤ b.limit
  loAligned : x.lo.toNat % 4096 = 0
  hiAligned : x.hi.toNat % 4096 = 0

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {x : Interval} {a : PAddr}

theorem Bounds.frame (h : Bounds b x) (hit : x.contains a) (aligned : a.toNat % 4096 = 0) :
    Slot.Frame b a :=
  ⟨Nat.le_trans h.lower hit.1,Nat.lt_of_lt_of_le hit.2 h.upper,aligned⟩

theorem stop_eq (p : Plan b) :
    (Track.region b).stop.toNat = (selectedCursor b).tail.toNat + bytesFor b.ram := by
  have max := (Captured.descriptorRegion p).inside.2
  have top := p.valid.top
  unfold bytesFor at max ⊢
  simp only [Track.Region.stop,Track.region,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,(Descriptor.sizes p.valid).2.2.1]
  omega

theorem ordered (p : Plan b) : (Track.region b).base < (Track.region b).stop := by
  have count := (countBounds p.valid).1
  rw [BitVec.lt_def,stop_eq p,bytesFor]
  change (selectedCursor b).tail.toNat < _
  omega

theorem Model.within (m : Model) (i : Item) :
    (m.used i.pool).lo ≤ (m.piece i).lo ∧ (m.piece i).hi ≤ (m.used i.pool).hi := by
  cases i with
  | mk k side =>
    cases side <;> simp only [piece,left,right,BitVec.ult_eq_decide,decide_eq_true_eq]
    all_goals split <;> simp only [BitVec.le_def] <;> omega

theorem Interval.positive (valid : x.nonempty = true) : x.lo < x.hi := by
  simpa only [BitVec.lt_def,nonempty,BitVec.ult_eq_decide,decide_eq_true_eq] using valid

theorem Model.usedPositive (m : Model) (i : Item) (valid : (m.piece i).nonempty = true) :
    (m.used i.pool).nonempty = true := by
  obtain ⟨lo,hi⟩ := m.within i
  simp only [Interval.nonempty,BitVec.ult_eq_decide,decide_eq_true_eq]
  exact Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le (Interval.positive valid) hi)

private theorem baseBound (p : Plan b) : trackedStart b ≤ Allocation.table b := by
  have low := (trackedBounds b.ram).1
  rw [BitVec.le_def,trackedStart,BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans low (Nat.le_of_lt p.bottom))

theorem highActive (p : Plan b) (supply : Captured.Supply b c r)
    (active : ((model b c).used .high).nonempty = true) :
    2^32 ≤ (Arena.ofBoot b).highBase.toNat ∧ (Arena.ofBoot b).highBase.toNat % 4096 = 0 ∧
      c.high.tail.toNat ≤ c.high.limit.toNat ∧ c.high.limit.toNat ≤ b.ram.limit ∧
      c.high.tail.toNat % 4096 = 0 := by
  have consumed : (Arena.ofBoot b).highBase.toNat < c.high.tail.toNat := Interval.positive active
  rcases supply.valid.high with ⟨empty,_⟩ | ⟨_,valid⟩
  · rw [empty] at consumed
    exact False.elim (Nat.not_lt_zero _ consumed)
  refine ⟨?_,?_,valid.ordered,valid.upper,valid.aligned⟩
  all_goals
    have positive := Nat.lt_of_lt_of_le consumed valid.ordered
    rw [supply.high] at positive
    have bound := Nat.lt_trans p.layout.after p.layout.top
    have align := p.layout.blobPage
    simp only [Arena.ofBoot,highStart,highEnd,lastBase,BitVec.toNat_ofNat] at positive ⊢
    split at positive
    · next take => rw [ite_eq_left take]; omega
    next no =>
      rw [ite_eq_right no]
      split at positive
      · next active => rw [ite_eq_left active]
      omega

theorem usedBounds (p : Plan b) (supply : Captured.Supply b c r) (k : Pool)
    (active : ((model b c).used k).nonempty = true) : Bounds b ((model b c).used k) := by
  have top := (endpoints p.valid).2
  cases k with
  | low =>
    have h := supply.valid.low
    refine ⟨baseBound p,?_,?_,h.aligned⟩
    · exact Nat.le_trans h.ordered (Nat.le_trans h.upper (Nat.le_of_eq top.symm))
    change (Allocation.table b).toNat % 4096 = 0
    rw [p.base]
    exact p.layout.kernelPage
  | high =>
    obtain ⟨above,align,ord,cap,last⟩ := highActive p supply active
    have first : (Allocation.table b).toNat ≤ 2^32 := by rw [p.table_eq]; decide +kernel
    exact ⟨Nat.le_trans (baseBound p) (Nat.le_trans first above),
      Nat.le_trans ord (Nat.le_trans cap (Nat.le_of_eq top.symm)),align,last⟩

theorem bounds (p : Plan b) (supply : Captured.Supply b c r) (i : Item)
    (valid : ((model b c).piece i).nonempty = true) : Bounds b ((model b c).piece i) := by
  have used := usedBounds p supply i.pool ((model b c).usedPositive i valid)
  obtain ⟨lo,hi⟩ := (model b c).within i
  have base : (model b c).d.base.toNat % 4096 = 0 := (Captured.descriptorRegion p).aligned
  have stop : (model b c).d.stop.toNat % 4096 = 0 := by
    change (Track.region b).stop.toNat % 4096 = 0
    rw [stop_eq p,bytesFor]
    have := (Captured.descriptorRegion p).aligned
    omega
  refine ⟨Nat.le_trans used.lower lo,Nat.le_trans hi used.upper,?_,?_⟩
  all_goals
    cases i with
    | mk k side =>
      cases side <;> simp only [Model.piece,Model.left,Model.right]
      all_goals try split
      all_goals first | exact base | exact stop | exact used.loAligned | exact used.hiAligned

end M0.Runtime.Metadata.Scan
