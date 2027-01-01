import M0.Runtime.Kspace.Table.Boot.Install.Series.Move
import M0.Runtime.Kspace.Table.DirectMap.Check.Index

/-! The forward move stays in the same table for every nonfinal
iteration. The exclusive end is unchanged even on the final move. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap Linear Linear.Fill
open Install.Leaf (cursorBase)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

variable {q : Request}

variable {src : State}

theorem Valid.index (h : Valid q) (more : i < q.steps) :
    Check.shiftedLevel q.page (q.address i) &&& 511 = Table.Enter.ord (q.index i) ∧
    q.index i < 512 := by
  obtain ⟨eq,lt⟩ := h.span.inside more
  rw [Check.indexLevel]
  change Table.Enter.ord (start q.page (pos q.page q.va i)) = _ ∧ _
  rw [eq,Nat.add_comm]
  exact ⟨rfl,by rw [Request.index,Nat.add_comm]; exact lt⟩

theorem Valid.more (h : Valid q) (more : i < q.steps) :
    q.bytes i ≠ 0 ∧ q.pc i = KA.cursorMap := by
  have ne : q.bytes i ≠ 0 := h.span.positive more
  exact ⟨ne,by rw [Request.pc,Loop.targetPCAt,ite_eq_right ne]; rfl⟩

theorem Span.encodes (h : Span l pa va n) (endAt : pa.toNat + n.toNat ≤ 2^54)
    (more : i < length l va n) : Borrow.Encode.Fits (pos l pa i) := by
  have size := (Page.fits_iff.mp (h.fitAt more)).1
  have positive := (units l).1
  obtain ⟨target,_,rest⟩ := h.addrs (Nat.le_of_lt more)
  exact ⟨by omega,(h.rangeAt (Nat.le_of_lt more)).aligned⟩

theorem Valid.range (h : Valid q) (more : i < q.steps) :
    (q.address i).ult q.stop = true ∧
    q.page.Fits (q.target i) (q.address i) (q.stop - q.address i) ∧
    Borrow.Encode.guardMask &&& q.target i = 0 := by
  have left : q.stop - q.address i = q.bytes i := by
    rw [Request.stop,Request.address,Request.bytes,pos,Series.left,← BitVec.sub_sub,
      BitVec.add_comm q.va q.amount,BitVec.add_sub_cancel]
  have bound := h.span.range.virtual
  have size := (Page.fits_iff.mp (h.span.fitAt more)).1
  have units := (units q.page).1
  obtain ⟨pa,va,n⟩ := h.span.addrs (Nat.le_of_lt more)
  rw [left]
  refine ⟨?_,h.span.fitAt more,?_⟩
  · rw [BitVec.ult_iff_toNat_lt,Request.stop,BitVec.toNat_add,Nat.mod_eq_of_lt bound,Request.address]
    omega
  exact (h.span.encodes h.top more).guard

theorem Valid.stay (h : Valid q) (some : 0 < i) (more : i < q.steps) :
    ¬Forward.Advance.crosses q.page q.lock (q.address (i-1)) := by
  rintro ⟨_,edge⟩
  have less : i-1 < q.steps := by omega
  rw [Forward.Inside.index,nextVA h less,Nat.sub_add_cancel some,(h.index more).1] at edge
  have value := congrArg BitVec.toNat edge
  rw [Table.Enter.ord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_trans (h.index more).2 (by decide)),Request.index] at value
  change i + q.first = 0 at value
  omega

theorem Valid.level (h : Valid q) (some : 0 < i) (more : i < q.steps) :
    q.levelAfter i = q.page :=
  ite_eq_right (h.stay some more)

theorem slotValue (q : Request) (i k : Nat) :
    Table.Enter.selected (q.table i) k =
      if q.first ≤ k ∧ k < q.first + i then
        PageEntry.value (q.target (k-q.first)) (Borrow.Leaf.byte q.word) q.exec else 0 := by
  rw [Request.table,selectedPages (exec := q.exec),Table.Enter.selectedZero]

theorem vacant (q : Request) (i : Nat) :
    Table.Enter.selected (q.table i) (q.index i) = 0 := by
  rw [slotValue,Request.index,ite_eq_right (by omega)]

end M0.Runtime.Kspace.Table.Boot.Install.Series
