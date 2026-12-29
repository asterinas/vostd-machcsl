import M0.Memory.FrameMeta.Extrema.Full

/-! The count guard starts at the instruction following the table length load.
Empty and oversized tables go to distinct error blocks before any row probe. -/
namespace M0.FrameMeta.Extrema
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Runtime
open M0.FrameMeta.Sites M0.Regions.Normalize

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def guardPC := rv_pc% KA.frameMeta [23]
def oversizedPC := rv_pc% KA.frameMeta [578]
def guardSites := enter.drop 23

variable {r : RegMap} {n : Nat} {m : Memory} {bank : RamBank}

private theorem check (r : RegMap) (m : Memory) (bank : RamBank) :
    Early.run guardPC ⟨r,m⟩ (guardSites.take 2) bank =
      some ((if bcond .BGEU (r.get 11) 513 then oversizedPC else (rv_pc% KA.frameMeta [25])),
        ⟨r.set 10 513,m⟩) := by
  have init : Early.run guardPC ⟨r,m⟩ [guardSites[0]] bank =
      some ((rv_pc% KA.frameMeta [24]),⟨r.set 10 513,m⟩) := by kernel_rfl
  exact run_chain init (branch (i := guardSites[1]) .BGEU 11 10 0x662 _ _ _ rfl)

theorem oversized (big : 513 ≤ (r.get 11).toNat) (m : Memory) (bank : RamBank) :
    Early.run guardPC ⟨r,m⟩ (guardSites.take 2) bank =
      some (oversizedPC,⟨r.set 10 513,m⟩) := by
  rw [check,bcond,ite_eq_left (by simp; exact Bool.eq_false_iff.mpr fun h => Nat.not_lt_of_ge big (BitVec.ult_iff_toNat_lt.mp h))]

private theorem nonzero (fits : (r.get 11).toNat < 513) (m : Memory) (bank : RamBank) :
    Early.run guardPC ⟨r,m⟩ (guardSites.take 3) bank =
      some ((if r.get 11 == 0 then Pass.low.exhausted else (rv_pc% KA.frameMeta [26])),
        ⟨r.set 10 513,m⟩) := by
  have step := check r m bank
  rw [bcond,ite_eq_right (by simp [BitVec.ult_iff_toNat_lt]; exact fits)] at step
  exact run_chain step (branch (i := guardSites[2]) .BEQ 11 0 0x34 _ _ _ rfl)

theorem empty (zero : r.get 11 = 0) (m : Memory) (bank : RamBank) :
    Early.run guardPC ⟨r,m⟩ (guardSites.take 3) bank =
      some (Pass.low.exhausted,⟨r.set 10 513,m⟩) := by
  rw [nonzero (by rw [zero]; decide),zero,ite_eq_left (by decide)]

theorem count (base : r.get 8 = KA.earlyInfo) (size : r.get 11 = BitVec.ofNat 64 n)
    (pos : 0 < n) (fits : n ≤ 512) (lo : Nat) (m : Memory) (bank : RamBank) :
    ∃ q, Seek .low q 0 n lo ∧
      Early.run guardPC ⟨r,m⟩ guardSites bank = some (Pass.low.search,⟨q,m⟩) := by
  have val : (r.get 11).toNat = n := by
    rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have step := nonzero (r := r) (by omega) m bank
  rw [ite_eq_right (by intro h; rw [beq_iff_eq.mp h] at val; simp at val; omega)] at step
  let q := (((((((r.set 10 513).set 14 0).set 13 0).set 10 (withWord (r.get 11) (· <<< 3))).set
    11 (withWord (r.get 11) (· <<< 4))).set 11 (widen .low (r.get 11))).set 10 6).set 12 0x4b
  have tail : Early.run (rv_pc% KA.frameMeta [26]) ⟨r.set 10 513,m⟩ (guardSites.drop 3) bank =
      some (Pass.low.search,⟨q,m⟩) := by unfold q; kernel_rfl
  refine ⟨q,⟨base,?_,rfl,rfl,rfl,rfl⟩,run_chain step tail⟩
  change widen .low (r.get 11) = _
  rw [size]
  exact wideCheck .low ⟨n,by omega⟩

/-- A successful scan starts with the length in a1, before either guard.
No branch decisions or execution traces are supplied by the caller. -/
theorem counted {head xs : List Region} {x : Region}
    (base : r.get 8 = KA.earlyInfo) (size : r.get 11 = BitVec.ofNat 64 (head ++ x :: xs).length)
    (skip : ∀ y ∈ head, tracked y.tag = false) (ok : tracked x.tag = true)
    (fits : (head ++ x :: xs).length ≤ 512) (rows : Rows bank m (cursor 0) (head ++ x :: xs))
    (bounds : Bounds x.start.toNat x.stop xs) :
    ∃ q, q.get 10 = x.start ∧ q.get 18 = BitVec.ofNat 64 (upper x.stop xs) ∧
      Early.run guardPC ⟨r,m⟩ (guardSites ++ path head x xs) bank =
        some (Pass.high.finish,⟨q,m⟩) := by
  have len : (head ++ x :: xs).length = head.length+1+xs.length := by simp; omega
  rw [len] at size fits
  obtain ⟨s,ready,start⟩ := count base size (by omega) fits x.start.toNat m bank
  obtain ⟨q,lo,hi,run⟩ := full (head := head) (xs := xs) ready skip ok fits rows bounds
  exact ⟨q,lo,hi,run_chain start run⟩

end M0.FrameMeta.Extrema
