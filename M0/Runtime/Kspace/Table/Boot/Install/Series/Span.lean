import M0.Runtime.Kspace.Table.DirectMap.Loop.Range

/-! The interval of equal-sized requests still handled by one table.
The run ends at the smaller of the two bounds, even when there is a
partial last page at this level. Addresses are independent. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

def start (l : Page) (va : PAddr) := va.toNat / l.width % 512

def length (l : Page) (va n : PAddr) := min (n.toNat / l.width) (512 - start l va)

def offset (l : Page) (i : Nat) : PAddr := BitVec.ofNat 64 (i*l.width)

def pos (l : Page) (x : PAddr) (i : Nat) := x + offset l i

def left (l : Page) (n : PAddr) (i : Nat) := n - offset l i

structure Span (l : Page) (pa va n : PAddr) : Prop where
  range : Loop.RangeAt pa va n
  fit : l.Fits pa va n
  first : largest pa va n = l

theorem units (l : Page) : 0 < l.width ∧ l.width % 4096 = 0 := by
  cases l with
  | base => decide +kernel
  | large d => cases d <;> decide +kernel

theorem zero (l : Page) (x : PAddr) : pos l x 0 = x ∧ left l x 0 = x := by
  simp [pos,left,offset]

theorem succ (l : Page) (x : PAddr) (i : Nat) :
    pos l x (i+1) = pos l x i + l.word ∧ left l x (i+1) = left l x i - l.word := by
  simp only [pos,left,offset,Nat.add_mul,Nat.one_mul,BitVec.ofNat_add,Page.word]
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.neg_add]

theorem Span.nonempty (h : Span l pa va n) : 0 < length l va n := by
  have available := (Page.fits_iff.mp h.fit).1
  have first : start l va < 512 := Nat.mod_lt _ (by decide)
  have one := (Nat.le_div_iff_mul_le (units l).1).mpr
    (show 1 * l.width ≤ n.toNat by omega)
  unfold length
  omega

theorem extent (atMost : i ≤ length l va n) :
    i * l.width ≤ n.toNat ∧ start l va + i ≤ 512 := by
  have lim := Nat.mod_lt (va.toNat / l.width) (by decide : 0 < 512)
  have le : i ≤ n.toNat / l.width := Nat.le_trans atMost (Nat.min_le_left ..)
  have room : i ≤ 512 - start l va := Nat.le_trans atMost (Nat.min_le_right ..)
  exact ⟨(Nat.le_div_iff_mul_le (units l).1).mp le,by unfold start at *; omega⟩

theorem Span.addrs (h : Span l pa va n) (atMost : i ≤ length l va n) :
    (pos l pa i).toNat = pa.toNat + i*l.width ∧
    (pos l va i).toNat = va.toNat + i*l.width ∧
    (left l n i).toNat + i*l.width = n.toNat := by
  have paEnd := h.range.physical
  have vaEnd := h.range.virtual
  have amount := (extent atMost).1
  have dist : (offset l i).toNat = i*l.width := Nat.mod_eq_of_lt (by omega)
  have fits : offset l i ≤ n := BitVec.le_def.mpr (by omega)
  rw [pos,pos,left,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_sub_of_le fits,dist]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),by omega⟩

theorem Span.rangeAt (h : Span l pa va n) (atMost : i ≤ length l va n) :
    Loop.RangeAt (pos l pa i) (pos l va i) (left l n i) := by
  obtain ⟨a,b,c⟩ := h.addrs atMost
  obtain ⟨nz,pEnd,vEnd,pAl,vAl,total⟩ := h.range
  have mult : i * l.width % 4096 = 0 := by rw [Nat.mul_mod,(units l).2]; simp
  have ne : va.toNat ≠ 0 := fun eq => nz (BitVec.eq_of_toNat_eq eq)
  refine ⟨?_,by omega,by omega,by omega,by omega,by omega⟩
  intro e
  rw [e] at b
  change 0 = _ at b
  omega

theorem Span.fitAt (h : Span l pa va n) (more : i < length l va n) :
    l.Fits (pos l pa i) (pos l va i) (left l n i) := by
  obtain ⟨a,b,c⟩ := h.addrs (Nat.le_of_lt more)
  have step := (extent (i := i+1) more).1
  rw [Nat.add_mul,Nat.one_mul] at step
  obtain ⟨_,ap,av⟩ := Page.fits_iff.mp h.fit
  rw [Page.fits_iff,a,b]
  exact ⟨by omega,by rw [Nat.add_mul_mod_self_right]; exact ap,
    by rw [Nat.add_mul_mod_self_right]; exact av⟩

end M0.Runtime.Kspace.Table.Boot.Install.Series
