import M0.Runtime.Kspace.Table.Loop.Series
import M0.Runtime.Kspace.Table.Loop.Link

/-! Distinguish a short supplied prefix from the completed constructor.
The short prefix reaches another allocator call with the payload page
unchanged. A full prefix restores the original guard and returns the
root descriptor with exactly the published child count. -/
namespace M0.Runtime.Kspace.Table.Loop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {img : Image} {root child : PAddr} {s u t : State}
    {f : Bytes} {d i j : Nat} {l : BitVec 8}
variable {r : RegMap} {x : BitVec 32} {n : BitVec 16} {a : PAddr} {m m' : Memory} {len : Nat}

theorem Cleared.afterFill (h : Cleared f i) (xs : List PAddr) :
    Cleared (fill f i xs) (i + xs.length) :=
  fun j lo hi => (unchanged (.inr lo)).trans (h j (by omega) hi)

variable [Board] {GF : BundledGFunctors} {α : Type} {w : Supply GF α}
    {a₀ a₁ a₂ : α} {xs : List PAddr}
    {hlc : HasLC} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {cpu : CPU}

def Ended (w : Supply GF α) (b : BootConfig) (r : RegMap) (root : PAddr) (d : Nat)
    (x : BitVec 32) (l : BitVec 8) (n : BitVec 16) (a : α) (t : State) :=
  ∃ s, Supplied w b r root d 512 x l n a s ∧ Leave.Post b r s t root x

omit [Board] [CurCtx] in
theorem Ended.fields (p : Plan b) (out : Ended w b r root d x l n a₁ t) :
    t.regs.get 10 = Slot.va root 0 ∧ Word t.mem (Unlock.flag b root) 1 0 ∧
    Word t.mem (physical KA.preemptInfo) 4 x ∧ Word t.mem (Slot.pa b root 0) 2 n ∧
    Word t.mem (Slot.pa b root 0 + 3) 1 l := by
  obtain ⟨s,⟨h,_⟩,done⟩ := out
  obtain ⟨m,released,counted⟩ := done.writes
  have addr : Leave.counter s = physical KA.preemptInfo := by
    rw [Leave.counter,Borrow.Guard.counter,h.gp]
    kernel_rfl
  have low : (Leave.counter s).toNat + 4 ≤ (Slot.pa b root 0).toNat := by
    rw [addr]
    exact Nat.le_trans (by decide +kernel) (h.slot.afterDataAt p 0 (by decide))
  have pos := Unlock.flag_nat h.slot p
  have level : (Slot.pa b root 0 + 3).toNat = (Slot.pa b root 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.slot.paAligned p 0 (by decide)) (by decide)
  exact ⟨done.result,done.unlocked,addr ▸ done.count,
    counted.keep (released.keep h.count (.inr (by omega))) (.inl low),
    counted.keep (released.keep h.level (.inr (by omega))) (.inl (by omega))⟩

variable [BootWindow] (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (calls : Calls w cpu cfg b rsw root d l)
include hc image p cov ram calls

theorem complete (seq : Sequence w a₀ xs a₁) (h : Supplied w b r root d i x l n a₀ s)
    (inner : l ≠ 1) (small : n.toNat ≤ i) (hi : i + xs.length = 512) (clear : Cleared f i) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (cursor i)
      (resources w cpu a₀ root f s) (rows w ++ Leave.rows) (Leave.exitPC r)
      iprop(∃ t : State, ⌜Ended w b r root d x l (n + BitVec.ofNat 16 xs.length) a₁ t⌝ ∗
        resources w cpu a₁ root (fill f i xs) t) := by
  have prefixPath := play hc image p cov ram calls seq h inner small (Nat.le_of_eq hi) clear
  rw [hi,show cursor 512 = Leave.entry by rfl] at prefixPath
  refine Binary.path.bind (post := Supplied w b r root d 512 x l (n + BitVec.ofNat 16 xs.length) a₁)
    (own := resources w cpu a₁ root (fill f i xs)) prefixPath ?_
  intro u out
  obtain ⟨t,last,done⟩ := Leave.run (rsw := rsw) cpu hc image p cov ram out.1.done
  apply ((last.frame (block root 4096 (fill f i xs))).frame (w.assets a₁)).consequence .rfl
  unfold resources
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨u,out,done⟩

theorem highHalf (seq : Sequence w a₀ xs a₁) (h : Supplied w b r root d 256 x l 0 a₀ s)
    (inner : l ≠ 1) (full : xs.length = 256) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.loopPC
      (resources w cpu a₀ root (fun _ => 0) s) (rows w ++ Leave.rows) (Leave.exitPC r)
      iprop(∃ t : State, ⌜Ended w b r root d x l 256 a₁ t⌝ ∗
        resources w cpu a₁ root (fill (fun _ => 0) 256 xs) t) := by
  have path := complete hc image p cov ram calls seq h inner (by decide) (by omega) (cleared 256)
  rw [full] at path
  exact path

/-- Continue a partially populated table. The prior entries are retained,
and the unfilled suffix remains clear after this batch. -/
theorem continueFrom (seq : Sequence w a₀ xs a₁)
    (h : Supplied w b r root d i x l n a₀ s) (inner : l ≠ 1)
    (small : n.toNat ≤ i) (hi : i + xs.length < 512)
    (clear : Cleared f i) (ro : ∀ {m}, w.ready a₁ m → ReadOnly img m) (elf : Next.ImageOK img) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (cursor i)
      (resources w cpu a₀ root f s) (rows w ++ requestRows) Next.allocator
      iprop(∃ t : State, ⌜∃ u, Supplied w b r root d (i+xs.length) x l
          (n + BitVec.ofNat 16 xs.length) a₁ u ∧
          Requested b u t root d (i+xs.length) (fill f i xs) l⌝ ∗
        resources w cpu a₁ root (fill f i xs) t) := by
  have prefixPath := play hc image p cov ram calls seq h inner small (Nat.le_of_lt hi) clear
  rw [show cursor (i + xs.length) = Enter.loopPC by rw [cursor,ite_eq_left hi]] at prefixPath
  refine Binary.path.bind
    (post := Supplied w b r root d (i+xs.length) x l (n + BitVec.ofNat 16 xs.length) a₁)
    (own := resources w cpu a₁ root (fill f i xs)) prefixPath ?_
  intro u out
  have zero := clear.afterFill xs _ (Nat.le_refl _) hi
  obtain ⟨t,last,done⟩ := request (rsw := rsw) (f := fill f i xs)
    cpu hc image p cov ram out.1.point hi inner (by rw [zero]; rfl) (ro out.2) elf
  apply (last.frame (w.assets a₁)).consequence .rfl
  unfold resources
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨u,out,done⟩

theorem continueToAllocator (seq : Sequence w a₀ xs a₁)
    (h : Supplied w b r root d i x l n a₀ s) (inner : l ≠ 1)
    (small : n.toNat ≤ i) (hi : i + xs.length < 512)
    (ro : ∀ {m}, w.ready a₁ m → ReadOnly img m) (elf : Next.ImageOK img) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (cursor i)
      (resources w cpu a₀ root (fun _ => 0) s) (rows w ++ requestRows) Next.allocator
      iprop(∃ t : State, ⌜∃ u, Supplied w b r root d (i+xs.length) x l
          (n + BitVec.ofNat 16 xs.length) a₁ u ∧
          Requested b u t root d (i+xs.length) (fill (fun _ => 0) i xs) l⌝ ∗
        resources w cpu a₁ root (fill (fun _ => 0) i xs) t) :=
  continueFrom hc image p cov ram calls seq h inner small hi (cleared i) ro elf

end M0.Runtime.Kspace.Table.Loop
