import M0.Runtime.Kspace.Table.Reserve.Spec
import M0.Runtime.Kspace.Table.Unlock.Spec
import M0.Runtime.Kspace.Table.AllocEntry.Success.Effect

/-! The coarse descriptor write during a claim can include tag word
seven. Defer that one obligation until the constructor publishes the
unlinked descriptor. Every free-list member retains its entire cell. -/
namespace M0.Runtime.Kspace.Table.Reserve
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t : State} {m n : Memory} {root child a z q : PAddr}
    {d k : Nat} {y : View}


private theorem outside (p : Plan b) (f : Slot.Frame b a) (g : Slot.Frame b z)
    (w : Writes m n q k) (lo : (Slot.pa b z 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b z 0).toNat + 64) (diff : z ≠ a) :
    Lists.Copy b m n a := by
  intro j x word small
  have gap := AllocEntry.Success.slotsApart p f g diff
  apply w.keep word
  unfold apart at *
  rw [Claim.position p f j small]
  omega

private structure Partial (b : BootConfig) (y : View) (child : PAddr) (m n : Memory) : Prop where
  fixed : ∀ {q k v}, Word m q k v → Fixed q k → Word n q k v
  member : ∀ {a}, Slot.Frame b a → Covered y a → Lists.Copy b m n a
  zero : ∀ {a}, a ≠ child → Slot.Frame b a → Word m (Slot.pa b a 7) 8 0 →
    Word n (Slot.pa b a 7) 8 0

private theorem start : Partial b y child m m :=
  ⟨fun w _ => w,by intro a f hit j x w small; exact w,fun _ _ w => w⟩

private theorem Partial.finish (h : Partial b y child m n)
    (free : Word n (Slot.pa b child 7) 8 0) : Keep b y m n := by
  refine ⟨h.fixed,h.member,?_⟩
  intro a frame old
  by_cases eq : a = child
  · exact eq ▸ free
  exact h.zero eq frame old

private theorem Partial.stack {u : Memory} (h : Partial b y child m n) (p : Plan b)
    (write : Writes n u q k) (lo : q.toNat + k ≤ initRoPA.toNat) : Partial b y child m u := by
  have cells {a} (f : Slot.Frame b a) : Lists.Copy b n u a := Lists.Copy.via p f write (Nat.le_trans lo (by decide +kernel))
  exact ⟨fun w area => write.keep (h.fixed w area) (.inl (Nat.le_trans lo area.1)),
    by intro a f hit j x word small; exact cells f (h.member f hit word small) small,
    fun diff f w => cells f (h.zero diff f w) (by decide)⟩

private theorem Partial.descriptor {u : Memory} (h : Partial b y child m n) (p : Plan b)
    (slot : Slot.Frame b z) (free : Away y z)
    (write : Writes n u q k) (lo : (Slot.pa b z 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b z 0).toNat + 64)
    (limit : z ≠ child → q.toNat + k ≤ (Slot.pa b z 0).toNat + 56) :
    Partial b y child m u := by
  have high := Nat.le_trans (slot.afterDataAt p 0 (by decide)) lo
  refine ⟨fun w area => write.keep (h.fixed w area) (.inr (Nat.le_trans area.2.1 high)),?_,?_⟩
  · intro a f hit j v word small
    have diff : z ≠ a := fun eq => free (eq ▸ hit)
    exact outside p f slot write lo hi diff (h.member f hit word small) small
  intro a diff f w
  have old := h.zero diff f w
  by_cases eq : z = a
  · subst z
    apply write.keep old
    exact .inl (by rw [Claim.position p f 7]; exact limit diff)
  exact outside p f slot write lo hi eq old (by decide)

variable {history : Refill.History}

theorem acquired (h : Reserve b m root y history) (p : Plan b) (room : AllocEntry.Room d)
    (low : 16 ≤ d) (parent : Slot.Frame b root) (frame : Slot.Frame b child)
    (free : Away y child) (effect : AllocEntry.Success.Effect b root child d m n) :
    Reserve b n root y history := by
  apply h.move
  apply Partial.finish _ effect.unlinked
  refine effect.preserveWith p room low parent frame (P := Partial b y child m) start
    (fun old write lo => old.stack p write (Nat.le_trans lo (by decide +kernel))) ?_
  intro m t z q k old f chosen write lo hi
  rcases chosen with ⟨rfl,stop⟩ | rfl
  · exact old.descriptor p f h.separate write lo hi (fun _ => by omega)
  exact old.descriptor p f free write lo hi (fun diff => False.elim (diff rfl))

theorem claimed {dst : PAddr} (h : Reserve b s.mem root y history) (p : Plan b)
    (slot : Slot.Frame b root) (low : (physical dst).toNat + 16 ≤ initRoPA.toNat)
    (post : Claim.Post b s t root dst) : Reserve b t.mem root y history := by
  obtain ⟨m,desc,args⟩ := post.writes
  have part : Partial b y root s.mem m :=
    start.descriptor p slot h.separate desc (Nat.le_refl _) (Nat.le_refl _)
      (fun diff => False.elim (diff rfl))
  exact h.move ((part.stack p args low).finish post.published.unlinked)

theorem changeFlag (h : Reserve b m root y history) (p : Plan b) (frame : Slot.Frame b child)
    (free : Away y child) (write : Writes m n (Unlock.flag b child) k)
    (short : k ≤ 4) :
    Reserve b n root y history := by
  have pos := Claim.flagPos p frame
  change Writes m n (Claim.flag b child) k at write
  apply h.move
  exact (start.descriptor p frame free write (by omega) (by omega)
    (fun _ => by omega)).finish
    (write.keep (tag h.stored frame free) (.inl (by rw [Claim.position p frame 7]; omega)))

theorem release (h : Reserve b m root y history) (p : Plan b) (frame : Slot.Frame b child)
    (free : Away y child) (write : Writes m n (Unlock.flag b child) 1) :
    Reserve b n root y history :=
  h.changeFlag p frame free write (by decide)

end M0.Runtime.Kspace.Table.Reserve
