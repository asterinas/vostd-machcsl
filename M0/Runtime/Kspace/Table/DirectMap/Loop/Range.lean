import M0.Runtime.Kspace.Table.DirectMap.Loop.Spec

/-! Advancing one fitting page preserves the two independent endpoints,
the 4 KiB alignments and the ability to select another page. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Loop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open Iris.BI Iris.ProofMode
variable {s t u : State} {d : Nat} {pa va n limit : PAddr} {c : Mapper} {l : Page}

theorem RangeAt.base (h : RangeAt pa va n) (more : n ≠ 0) :
    Page.base.Fits pa va n := by
  have positive : n.toNat ≠ 0 := fun eq => more (BitVec.eq_of_toNat_eq eq)
  have multiple := h.multiple
  exact Page.fits_iff.mpr ⟨by change 4096 ≤ _; omega,h.aligned,h.target⟩

theorem RangeAt.advance (h : RangeAt pa va n) (fit : l.Fits pa va n) :
    Progress pa va n l := by
  have step : 0 < l.width ∧ l.width % 4096 = 0 := by
    cases l with
    | base => decide +kernel
    | large i => cases i <;> decide +kernel
  have available := (Page.fits_iff.mp fit).1
  have sized : l.word ≤ n := BitVec.le_def.mpr (Nat.le_trans (Nat.le_of_eq l.bytes) available)
  have account : (n - l.word).toNat + l.width = n.toNat := by
    rw [BitVec.toNat_sub_of_le sized,l.bytes,Nat.sub_add_cancel available]
  have physical : (pa + l.word).toNat = pa.toNat + l.width := by
    rw [BitVec.toNat_add,l.bytes,Nat.mod_eq_of_lt (by have := h.physical; omega)]
  have virtual : (va + l.word).toNat = va.toNat + l.width := by
    rw [BitVec.toNat_add,l.bytes,Nat.mod_eq_of_lt (by have := h.virtual; omega)]
  refine ⟨?_,by omega,account,physical,virtual⟩
  obtain ⟨_,paEnd,vaEnd,al,atTarget,units⟩ := h
  refine ⟨?_,by omega,by omega,by omega,by omega,by omega⟩
  intro eq
  rw [eq] at virtual
  change 0 = _ at virtual
  omega

theorem RangeAt.progress (h : RangeAt pa va n) (more : n ≠ 0) :
    Progress pa va n (largest pa va n) :=
  h.advance (largest_fits (h.base more))

theorem Range.address (h : Range limit pa n) :
    (direct pa).toNat = 0xffff800000000000 + pa.toNat := by
  have high := h.bounds.high
  have low := h.account
  change (0xffff800000000000 + pa.toNat) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem Range.ne (h : Range limit pa n) : direct pa ≠ 0 := by
  intro eq
  have addr := h.address
  rw [eq] at addr
  change 0 = 0xffff800000000000 + pa.toNat at addr
  omega

theorem Range.toAt (h : Range limit pa n) : RangeAt pa (direct pa) n := by
  have high := h.bounds.high
  have endAt := h.bounds.aligned
  have start := h.aligned
  have addr := h.address
  have total := h.account
  exact ⟨h.ne,by omega,by omega,h.aligned,by omega,by omega⟩

theorem Range.base (h : Range limit pa n) (more : n ≠ 0) :
    Page.base.Fits pa (direct pa) n := h.toAt.base more

theorem SentAt.progressAt (h : SentAt c s t d pa va n) (range : RangeAt pa va n) (more : n ≠ 0) :
    RangeAt (t.regs.get (Mapper.ahead c)) (t.regs.get (Mapper.virt c)) (t.regs.get (Mapper.len c)) ∧
    (t.regs.get (Mapper.len c)).toNat < n.toNat ∧
    (t.regs.get (Mapper.ahead c)).toNat = pa.toNat + (largest pa va n).width ∧
    (t.regs.get (Mapper.virt c)).toNat = va.toNat + (largest pa va n).width ∧
    (t.regs.get (Mapper.len c)).toNat + (largest pa va n).width = n.toNat := by
  obtain ⟨_,_,_,_,sent⟩ := h
  have step := range.progress more
  rw [sent.following,sent.target,sent.size]
  exact ⟨step.range,step.smaller,step.physical,step.virtual,step.account⟩

theorem Sent.progress (h : Sent s t d pa n) (range : Range limit pa n) (more : n ≠ 0) :
    Range limit (t.regs.get 25) (t.regs.get 19) ∧
    t.regs.get 20 = direct (t.regs.get 25) ∧
    (t.regs.get 19).toNat < n.toNat ∧
    (t.regs.get 25).toNat = pa.toNat + (selected pa n).width ∧
    (t.regs.get 19).toNat + (selected pa n).width = n.toNat := by
  obtain ⟨nextRange,smaller,offset,_,left⟩ := SentAt.progressAt (c := .linear) (s := s)
    (t := t) (d := d) h range.toAt more
  have total := range.account
  change (t.regs.get 25).toNat = _ at offset
  change (t.regs.get 19).toNat + _ = _ at left
  refine ⟨⟨range.bounds,by omega,nextRange.aligned⟩,?_,smaller,offset,left⟩
  obtain ⟨_,_,_,_,sent⟩ := h
  erw [sent.target,sent.following,direct_add]

end M0.Runtime.Kspace.Table.DirectMap.Loop
