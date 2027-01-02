import M0.Runtime.Kspace.Table.Cached.Archive
import M0.Runtime.Kspace.Table.AllocEntry.Success.Effect
import M0.Runtime.Kspace.Table.Pages.Resume
import M0.Runtime.Kspace.Table.Loop.Spec
import M0.Runtime.Kspace.Table.Boot.Root

/-! The count field and the child lock are disjoint from the
descriptor bytes read by the next cursor. A fresh child belongs to
the pending cache and therefore cannot alias an earlier table. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Pool.Transfer.Pools (View)
open Report (Word)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {b : BootConfig} {m n : Memory} {root a q : PAddr} {y y' : View}
    {used pending xs : List PAddr} {held : Option PAddr} {k d : Nat}

namespace Archive

theorem descriptor (h : Archive b root y used pending m held) (p : Plan b)
    (frame : Slot.Frame b a) (w : Writes m n q k)
    (lo : (Slot.pa b a 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b a 0).toNat + 64)
    (safe : a ∉ root :: used ∨
      (a = root ∧ q.toNat + k ≤ (Slot.pa b a 0).toNat + 2) ∨
      ((a = root ∨ some a = held) ∧ (Slot.pa b a 0).toNat + 4 ≤ q.toNat)) :
    Archive b root y used pending n held := by
  apply h.copy p w.toShape
  intro z addr len x slot _ member lower upper parent locked word
  apply w.keep word
  by_cases eq : z = a
  · subst z
    rcases safe with fresh | ⟨r,small⟩ | ⟨r,large⟩
    · exact False.elim (fresh member)
    · exact .inl (Nat.le_trans small (parent r).1)
    exact .inr (Nat.le_trans (r.elim (fun e => (parent e).2) locked) large)
  have sep := AllocEntry.Success.slotsApart p frame slot eq
  unfold apart at sep ⊢
  omega

theorem unlock (h : Archive b root y used pending m held) (p : Plan b)
    (frame : Slot.Frame b a) (w : Writes m n (Claim.flag b a) 1)
    (target : a = root ∨ some a = held) : Archive b root y used pending n held := by
  have pos := Claim.flagPos p frame
  exact h.descriptor p frame w (by omega) (by omega) (.inr (.inr ⟨target,by omega⟩))

theorem release (h : Archive b root y used pending m (some a)) (p : Plan b)
    (frame : Slot.Frame b a) (w : Writes m n (Claim.flag b a) 1)
    (zero : Word n (Claim.flag b a) 1 0) : Archive b root y used pending n := by
  have kept := h.unlock p frame w (.inr rfl)
  refine ⟨kept.frame,kept.separate,kept.stray,kept.space,?_⟩
  intro z hit
  obtain ⟨child,away,free,lock⟩ := kept.children z hit
  refine ⟨child,away,free,fun _ => ?_⟩
  by_cases same : z = a
  · subst z; exact zero
  exact lock (fun eq => same (Option.some.inj eq))

theorem acquire (h : Archive b root y used (a :: xs) m) (p : Plan b)
    (room : AllocEntry.Room d) (low : 16 ≤ d) (child : Slot.Frame b a)
    (diff : a ≠ root) (unique : a ∉ xs) (away : Reserve.Away y a)
    (effect : AllocEntry.Success.Effect b root a d m n) :
    Archive b root y (a :: used) xs n (some a) := by
  have fresh : a ∉ root :: used := by
    intro hit
    rcases List.mem_cons.mp hit with eq | mem
    · exact diff eq
    exact (h.children a mem).2.2.1 List.mem_cons_self
  have kept := effect.preserveWith (P := fun t => Archive b root y used (a :: xs) t)
    p room low h.frame child h
    (fun prior writes lo => prior.stack p writes (Nat.le_trans lo (by decide +kernel)))
    (fun prior frame touched writes lo hi => prior.descriptor p frame writes lo hi
      (touched.elim (fun e => .inr (.inl e)) (fun eq => .inl (eq.symm ▸ fresh))))
  refine ⟨kept.frame,kept.separate,kept.stray,kept.space,?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | old
  · obtain ⟨l,parent,data,space⟩ := effect.descriptor
    exact ⟨⟨child,diff,space,l,parent,data⟩,away,unique,fun ne => False.elim (ne rfl)⟩
  obtain ⟨entry,safe,left,released⟩ := kept.children z old
  exact ⟨entry,safe,fun mem => left (List.mem_cons_of_mem _ mem),fun _ => released (by simp)⟩

variable {s t : State} {old : PAddr} {l : BitVec 8} {f : Bytes} {i : Nat}

theorem served (h : Archive b root y used pending s.mem) (p : Plan b)
    (out : Served b s t d xs a old l) (low : 48 ≤ d) : Archive b root y used pending t.mem :=
  h.copy p out.post.shape fun frame _ _ lo _ _ _ word =>
    out.post.keep word (Pages.away (out.enough low)
      (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo))

theorem requested (h : Archive b root y used pending s.mem) (p : Plan b)
    (out : Loop.Requested b s t root d i f l) : Archive b root y used pending t.mem := by
  obtain ⟨_,enter,ready,call⟩ := out.trace
  exact (h.stack p enter.writes (Boot.rootBelow ready.room.frame)).stack p call.writes
    ready.room.below

end Archive
end M0.Runtime.Kspace.Table.Cached
