import M0.Layout.BootConfig

/-! Physical partitions for one bank, a kernel image and a device tree.
Compute all exclusive endpoints in Nat before encoding RV64 words. -/
namespace M0.Regions.Normalize
open MachCSL

structure Region where
  start : BitVec 64
  size : BitVec 64
  tag : BitVec 8
  deriving DecidableEq, Repr

def Region.stop (x : Region) := x.start.toNat + x.size.toNat

def Region.contains (x : Region) (a : Nat) :=
  x.start.toNat ≤ a ∧ a < x.stop

def Partition (lo hi : Nat) : List Region → Prop
  | [] => lo = hi
  | x :: rest => x.start.toNat = lo ∧ x.size.toNat > 0 ∧ lo % 4096 = 0 ∧
      x.size.toNat % 4096 = 0 ∧ Partition x.stop hi rest

theorem Partition.bounds {lo hi : Nat} {rs : List Region} (hp : Partition lo hi rs) :
    lo ≤ hi ∧ ∀ x ∈ rs, lo ≤ x.start.toNat ∧ x.stop ≤ hi := by
  induction rs generalizing lo with
  | nil => simp only [Partition] at hp; simp [hp]
  | cons x rs ih =>
    obtain ⟨hs,_,_,_,ht⟩ := hp
    obtain ⟨he,hall⟩ := ih ht
    have hm : lo ≤ x.stop := by unfold Region.stop; omega
    refine ⟨Nat.le_trans hm he, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · subst y; exact ⟨Nat.le_of_eq hs.symm, he⟩
    exact ⟨Nat.le_trans hm (hall y h).1, (hall y h).2⟩

theorem Partition.separated {lo hi : Nat} {rs : List Region} (hp : Partition lo hi rs) :
    rs.Pairwise fun x y => x.stop ≤ y.start.toNat := by
  induction rs generalizing lo with
  | nil => exact .nil
  | cons x rs ih =>
    obtain ⟨_,_,_,_,ht⟩ := hp
    exact .cons (fun y hy => (ht.bounds.2 y hy).1) (ih ht)

theorem Partition.covers {lo hi : Nat} {rs : List Region} (hp : Partition lo hi rs)
    (a : Nat) (h : lo ≤ a) (e : a < hi) : ∃ x ∈ rs, x.contains a := by
  induction rs generalizing lo with
  | nil => rw [Partition] at hp; omega
  | cons x rs ih =>
    obtain ⟨hs,_,_,_,ht⟩ := hp
    by_cases hc : a < x.stop
    · exact ⟨x, List.mem_cons_self, by rw [Region.contains, hs]; exact ⟨h,hc⟩⟩
    obtain ⟨y,hy,ha⟩ := ih ht (by omega)
    exact ⟨y, List.mem_cons_of_mem _ hy, ha⟩


def span (a z : Nat) (tag : BitVec 8) : Region :=
  ⟨BitVec.ofNat 64 a, BitVec.ofNat 64 (z - a), tag⟩

theorem span_eq {a z : Nat} (h : a < z) (ht : z < 2^64) (tag : BitVec 8) :
    (span a z tag).start.toNat = a ∧ (span a z tag).size.toNat = z - a ∧
    (span a z tag).stop = z := by
  simp only [span, Region.stop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2^64 by omega),
    Nat.mod_eq_of_lt (show z - a < 2^64 by omega)]
  exact ⟨trivial,trivial,by omega⟩

theorem Partition.prepend {a z hi : Nat} {rs : List Region} {tag : BitVec 8}
    (h : a < z) (ht : z < 2^64) (ha : a % 4096 = 0) (hz : z % 4096 = 0)
    (hp : Partition z hi rs) : Partition a hi (span a z tag :: rs) := by
  obtain ⟨hs,hn,he⟩ := span_eq h ht tag
  rw [Partition,hs,hn,he]
  exact ⟨rfl,by omega,ha,by omega,hp⟩

structure RegionLayout where
  ram : RamBank
  kernelStart : Nat
  kernelEnd : Nat
  dtbStart : Nat
  dtbEnd : Nat

namespace RegionLayout

def pageBytes (n : Nat) := ((n + 4095) / 4096) * 4096

def ofBoot (b : BootConfig) (phys size : Nat) : RegionLayout :=
  ⟨b.ram, phys, phys + pageBytes size, b.dtbStart, b.dtbStart + pageBytes b.dtbBytes⟩

def main (l : RegionLayout) := span l.kernelEnd l.dtbStart 8

def regions (l : RegionLayout) : List Region :=
  [span 0 l.ram.base 1, span l.ram.base l.kernelStart 8,
   span l.kernelStart l.kernelEnd 4, l.main,
   span l.dtbStart l.dtbEnd 5, span l.dtbEnd l.ram.limit 8]

/-- This shape contains a nonempty free interval on each side of
both reservations. A different shape requires a different table. -/
structure Valid (l : RegionLayout) : Prop where
  low : 0 < l.ram.base
  before : l.ram.base < l.kernelStart
  kernel : l.kernelStart < l.kernelEnd
  gap : l.kernelEnd < l.dtbStart
  blob : l.dtbStart < l.dtbEnd
  after : l.dtbEnd < l.ram.limit
  top : l.ram.limit < 2^64
  basePage : l.ram.base % 4096 = 0
  startPage : l.kernelStart % 4096 = 0
  kernelPage : l.kernelEnd % 4096 = 0
  dtbPage : l.dtbStart % 4096 = 0
  blobPage : l.dtbEnd % 4096 = 0
  topPage : l.ram.limit % 4096 = 0

variable {l : RegionLayout}

theorem Valid.partition (h : l.Valid) : Partition 0 l.ram.limit l.regions := by
  obtain ⟨a,b,c,d,e,f,t,pa,pb,pc,pd,pe,pf⟩ := h
  exact Partition.prepend a (by omega) rfl pa <|
    Partition.prepend b (by omega) pa pb <|
    Partition.prepend c (by omega) pb pc <|
    Partition.prepend d (by omega) pc pd <|
    Partition.prepend e (by omega) pd pe <|
    Partition.prepend f t pe pf (by rw [Partition])

theorem Valid.usable (h : l.Valid) (x : Region) (hx : x ∈ l.regions) (ht : x.tag = 8) :
    l.ram.contains x.start x.size.toNat ∧
    (x.stop ≤ l.kernelStart ∨ l.kernelEnd ≤ x.start.toNat) ∧
    (x.stop ≤ l.dtbStart ∨ l.dtbEnd ≤ x.start.toNat) := by
  obtain ⟨_,b,c,d,e,f,t,_⟩ := h
  simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h <;> subst x
  · exact absurd ht (by simp [span])
  · obtain ⟨hs,hn,he⟩ := span_eq b (by omega) 8
    exact ⟨⟨by omega,by omega⟩, .inl (Nat.le_of_eq he), .inl (by omega)⟩
  · exact absurd ht (by simp [span])
  · unfold main
    obtain ⟨hs,hn,he⟩ := span_eq d (by omega) 8
    exact ⟨⟨by omega,by omega⟩, .inr (Nat.le_of_eq hs.symm), .inl (Nat.le_of_eq he)⟩
  · exact absurd ht (by simp [span])
  · obtain ⟨hs,hn,he⟩ := span_eq f t 8
    exact ⟨⟨by omega,by omega⟩, .inr (by omega), .inr (Nat.le_of_eq hs.symm)⟩

theorem main_mem (l : RegionLayout) : l.main ∈ l.regions := by simp [regions]

theorem Valid.mainSize (h : l.Valid) :
    l.main.start.toNat = l.kernelEnd ∧ l.main.size.toNat = l.dtbStart - l.kernelEnd ∧
      l.main.stop = l.dtbStart :=
  span_eq h.gap (Nat.lt_trans h.blob (Nat.lt_trans h.after h.top)) 8

theorem Valid.largest (h : l.Valid)
    (lo : l.kernelStart - l.ram.base ≤ l.dtbStart - l.kernelEnd)
    (hi : l.ram.limit - l.dtbEnd ≤ l.dtbStart - l.kernelEnd)
    (x : Region) (hx : x ∈ l.regions) (ht : x.tag = 8) :
    x.size.toNat ≤ l.main.size.toNat := by
  have hn := h.mainSize.2.1
  obtain ⟨_,b,c,d,e,f,t,_⟩ := h
  simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h <;> subst x
  · exact absurd ht (by simp [span])
  · rw [(span_eq b (by omega) 8).2.1, hn]; exact lo
  · exact absurd ht (by simp [span])
  · exact Nat.le_refl _
  · exact absurd ht (by simp [span])
  · rw [(span_eq f t 8).2.1, hn]; exact hi

end RegionLayout
end M0.Regions.Normalize
