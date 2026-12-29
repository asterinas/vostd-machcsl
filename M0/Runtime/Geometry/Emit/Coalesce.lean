import M0.Code.Advance
import M0.Runtime.Geometry.Emit.Compact
import M0.Memory.FrameMeta.Extrema.Steps

/-! The equal-tag branch of in-place compaction. The last output row
and the current input row can be at different indices. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge
open M0.FrameMeta.Extrema (Field readAt branch)

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

def comparePC := rv_next% base [287]
def addPC := rv_next% base [273]
def equalSites : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.normalizeRegions [273]), (rv_pc% KA.normalizeRegions [278])]
def compareSites := normalizeRegions_at283.drop 4

private def atVA (off : Nat) := tmp + word off

private def fits (off size : Nat) :=
  let a := atVA off
  let s := Span.mk (phys tmp) 0x3008 (fun _ => 0)
  legal a size = true ∧ s.covers (physical a) size = true ∧ s.offset (physical a) = off

private theorem cells (i : Fin 512) : fits (i.val*24 + 8) 8 ∧ fits (i.val*24 + 16) 1 := by
  have all : ∀ j : Fin 512, fits (j.val*24 + 8) 8 ∧ fits (j.val*24 + 16) 1 := by
    unfold fits
    decide +kernel
  exact all i

private theorem field {off n : Nat} (ok : fits off n) (xs dst : Bytes) :
    Field bootMachine.ram (work xs dst) (atVA off) n (read xs off n) := by
  obtain ⟨hl,hc,ho⟩ := ok
  change (Span.mk (phys tmp) 0x3008 xs).covers (physical (atVA off)) n = true at hc
  change (Span.mk (phys tmp) 0x3008 xs).offset (physical (atVA off)) = off at ho
  refine ⟨hl,?_⟩
  simp only [Report.Word,work,Early.access,hc,ite_true,Span.read,ho,Span.set]

def pointers (r : RegMap) (i j : Fin 512) :=
  r.get 11 = tmp + word (i.val*24 + 24) ∧ r.get 14 = tmp + word (j.val*24 + 16)

private theorem offset {b k d : Nat} (imm : BitVec 12)
    (ok : word k + BitVec.signExtend 64 imm = word d) :
    tmp + word (b+k) + BitVec.signExtend 64 imm = atVA (b+d) := by
  simp only [atVA,word,BitVec.ofNat_add,BitVec.add_assoc]
  unfold word at ok
  rw [ok]

def tags (r : RegMap) (a b : BitVec 8) :=
  (r.set 5 (Load.extend .lbu a)).set 6 (Load.extend .lbu b)

theorem test {r : RegMap} {i j : Fin 512} (p : pointers r i j) (xs dst : Bytes) :
    let a := read xs (j.val*24+16) 1
    let b := read xs (i.val*24+16) 1
    Early.run comparePC ⟨r,work xs dst⟩ compareSites =
      some ((if a == b then addPC else (rv_next% base [290])),⟨tags r a b,work xs dst⟩) := by
  dsimp only
  rw [show compareSites = [normalizeRegions_at283[4],normalizeRegions_at283[5],normalizeRegions_at283[6]] by rfl]
  rw [readAt .lbu 5 14 0 _ (rv_next% base [288]) (field (cells j).2 xs dst)
    (by rw [effective,p.2]; exact offset (k := 16) _ (by rfl))]
  rw [readAt .lbu 6 11 4088 _ (rv_next% base [289]) (field (cells i).2 xs dst) (by
    change r.get 11 + BitVec.signExtend 64 (4088#12) = _
    rw [p.1]; exact offset (k := 24) _ (by rfl))]
  refine branch .BEQ 5 6 0x1fcc addPC (rv_next% base [290]) _ ?_
  suffices h : ∀ a b : BitVec 8, (a.setWidth 64 == b.setWidth 64) = (a == b) from h _ _
  intro a b
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  constructor
  · intro he
    have eq := congrArg BitVec.toNat he
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at eq
    exact BitVec.eq_of_toNat_eq eq
  exact fun h => congrArg _ h

def sizeAt (xs : Bytes) (i : Fin 512) := read xs (i.val*24+8) 8
def joined (xs : Bytes) (i j : Fin 512) :=
  write xs (i.val*24+8) 8 (sizeAt xs i + sizeAt xs j)
def resume (r : RegMap) := if r.get 28 == r.get 10 then (rv_next% base [299]) else (rv_next% base [278])

private def updated (r : RegMap) (x y : Addr) := ((r.set 5 x).set 6 y).set 5 (x+y)

private theorem add {r : RegMap} {i j : Fin 512} (p : pointers r i j) (xs dst : Bytes) :
    Early.run addPC ⟨r,work xs dst⟩ equalSites =
      some (resume r,⟨updated r (sizeAt xs i) (sizeAt xs j),work (joined xs i j) dst⟩) := by
  rw [show equalSites = [equalSites[0],equalSites[1],equalSites[2],equalSites[3],equalSites[4]] by rfl]
  rw [readAt .ld 5 11 4080 _ (rv_next% base [274]) (field (cells i).1 xs dst)
    (by rw [effective,p.1]; exact offset (k := 24) _ (by rfl))]
  rw [readAt .ld 6 14 4088 _ (rv_next% base [275]) (field (cells j).1 xs dst) (by
    change r.get 14 + BitVec.signExtend 64 (4088#12) = _
    rw [p.2]; exact offset (k := 16) _ (by rfl))]
  let u := (r.set 5 (sizeAt xs i)).set 6 (sizeAt xs j)
  change Early.run (rv_next% base [276]) ⟨u.set 5 (applyWord (· + ·) (sizeAt xs i) (sizeAt xs j)),work xs dst⟩
    [equalSites[3],equalSites[4]] = _
  rw [applyWord_eq]
  unfold work
  obtain ⟨hl,hc,ho⟩ := (cells i).1
  rw [run_store .sd 11 5 4080 _ (rv_next% base [277]) (i.val*24+8)
    (by kernel_rfl) rfl (by kernel_rfl) (by
      change r.get 11 + BitVec.signExtend 64 (4080#12) = _
      rw [p.1]; exact offset (k := 24) _ (by rfl)) hl hc ho]
  exact branch .BEQ 28 10 0x4c (rv_next% base [299]) (rv_next% base [278]) (r.get 28 == r.get 10) (by rfl)

theorem coalesce {r : RegMap} {i j : Fin 512} (p : pointers r i j) (xs dst : Bytes)
    (same : read xs (j.val*24+16) 1 = read xs (i.val*24+16) 1) :
    ∃ q, Early.run comparePC ⟨r,work xs dst⟩ (compareSites ++ equalSites) =
      some (resume r,⟨q,work (joined xs i j) dst⟩) ∧
      ∀ k : Reg, k ≠ 5#5 → k ≠ 6#5 → q.get k = r.get k := by
  have check := test p xs dst
  dsimp only at check
  rw [same,beq_self_eq_true,ite_eq_left rfl] at check
  let u := tags r (read xs (i.val*24+16) 1) (read xs (i.val*24+16) 1)
  have h : pointers u i j := p
  refine ⟨updated u (sizeAt xs i) (sizeAt xs j),run_chain check (add h xs dst),?_⟩
  intro k h5 h6
  simp [updated,u,tags,RegMap.get,RegMap.set,h5,h6]

theorem tag {x : Region} {xs : Bytes} {off : Nat} (h : x.atOffset xs off) :
    read xs (off+16) 1 = x.tag := by
  apply bv_eq_of_bytes (n := 1)
  intro j hj
  obtain rfl : j = 0 := by omega
  rw [nth_read _ _ _ _ (by decide),Nat.add_zero,h.2.2]
  simp [nthByte]

def unionRow (x y : Region) : Region := ⟨x.start,x.size + y.size,x.tag⟩

theorem union_size {x y : Region} (adjacent : x.stop = y.start.toNat) (top : y.stop < 2^64) :
    (unionRow x y).size.toNat = x.size.toNat + y.size.toNat := by
  unfold Region.stop at adjacent top
  rw [unionRow,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem union_stop {x y : Region} (adjacent : x.stop = y.start.toNat) (top : y.stop < 2^64) :
    (unionRow x y).stop = y.stop := by
  rw [Region.stop,union_size adjacent top]
  change x.start.toNat + _ = _
  unfold Region.stop at adjacent ⊢
  omega

theorem combine {r : RegMap} {i j : Fin 512} (p : pointers r i j) (xs dst : Bytes)
    {x y : Region} (left : x.atOffset xs (i.val*24)) (right : y.atOffset xs (j.val*24))
    (same : x.tag = y.tag) :
    let out := joined xs i j
    let merged : Region := ⟨x.start,x.size + y.size,x.tag⟩
    (∃ q, Early.run comparePC ⟨r,work xs dst⟩ (compareSites ++ equalSites) =
      some (resume r,⟨q,work out dst⟩) ∧
      ∀ k : Reg, k ≠ 5#5 → k ≠ 6#5 → q.get k = r.get k) ∧
    merged.atOffset out (i.val*24) ∧
    ∀ k, k < i.val*24+8 ∨ i.val*24+16 ≤ k → out k = xs k := by
  dsimp only
  refine ⟨coalesce p xs dst ((tag right).trans (same.symm.trans (tag left).symm)),?_,?_⟩
  · simp (disch := omega) only [Region.atOffset,joined,sizeAt,readDisjoint,readBack,
      left.1,left.2.1,right.2.1,true_and]
    rw [write,ite_eq_right (by omega)]
    exact left.2.2
  · intro k hk
    rw [joined,write,ite_eq_right (by omega)]

/-- Adjacency is required to interpret the machine's size addition as
the union of the two regions. The code only compares tags. -/
theorem coalesceAdjacent {r : RegMap} {i j : Fin 512} (p : pointers r i j) (xs dst : Bytes)
    {x y : Region} (left : x.atOffset xs (i.val*24)) (right : y.atOffset xs (j.val*24))
    (same : x.tag = y.tag) (adjacent : x.stop = y.start.toNat) (top : y.stop < 2^64) :
    let out := joined xs i j
    let merged : Region := ⟨x.start,x.size + y.size,x.tag⟩
    (∃ q, Early.run comparePC ⟨r,work xs dst⟩ (compareSites ++ equalSites) =
      some (resume r,⟨q,work out dst⟩) ∧
      ∀ k : Reg, k ≠ 5#5 → k ≠ 6#5 → q.get k = r.get k) ∧
    merged.atOffset out (i.val*24) ∧ merged.stop = y.stop ∧
    ∀ k, k < i.val*24+8 ∨ i.val*24+16 ≤ k → out k = xs k := by
  obtain ⟨run,row,keep⟩ := combine p xs dst left right same
  exact ⟨run,row,union_stop adjacent top,keep⟩

end M0.Runtime.Geometry.Normalize.Compact
