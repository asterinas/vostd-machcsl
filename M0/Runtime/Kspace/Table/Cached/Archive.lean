import M0.Runtime.Kspace.Table.Reserve.Spec
import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Spec
import M0.Runtime.Kspace.Table.Claim.Memory

/-! Metadata of all constructed nodes, including the root. Children
are kept in allocation-stack order. A newly installed child may still
be locked until the loop executes its release store. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Pool.Transfer.Pools (View)
open Report (Word)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {b : BootConfig} {m n : Memory} {root a q : PAddr} {y y' : View}
    {used pending xs : List PAddr} {held : Option PAddr} {k d : Nat}

structure Child (b : BootConfig) (root z : PAddr) (m : Memory) : Prop where
  frame : Slot.Frame b z
  distinct : z ≠ root
  space : Has m (Claim.flag b z) 4
  data : ∃ l : BitVec 8, Word m (Slot.pa b root 0 + 3) 1 l ∧
    Word m (Slot.pa b z 0) 4 (AllocEntry.Claimed.data l)

structure Archive (b : BootConfig) (root : PAddr) (y : View) (used pending : List PAddr)
    (m : Memory) (held : Option PAddr := none) : Prop where
  frame : Slot.Frame b root
  separate : Reserve.Away y root
  stray : Word m (Slot.pa b root 0 + 2) 1 0
  space : Has m (Claim.flag b root) 4
  children : ∀ z ∈ used, Child b root z m ∧ Reserve.Away y z ∧ z ∉ pending ∧
    (some z ≠ held → Word m (Claim.flag b z) 1 0)

namespace Archive

theorem copy (h : Archive b root y used pending m held) (p : Plan b) (shape : Shape m n)
    (keep : ∀ {z q k x}, Slot.Frame b z → Reserve.Away y z → z ∈ root :: used →
      (Slot.pa b z 0).toNat ≤ q.toNat → q.toNat + k ≤ (Slot.pa b z 0).toNat + 5 →
      (z = root → (Slot.pa b z 0).toNat + 2 ≤ q.toNat ∧
        q.toNat + k ≤ (Slot.pa b z 0).toNat + 4) →
      (some z = held → q.toNat + k ≤ (Slot.pa b z 0).toNat + 4) →
      Word m q k x → Word n q k x) : Archive b root y used pending n held := by
  have pos₂ : (Slot.pa b root 0 + 2).toNat = (Slot.pa b root 0).toNat + 2 :=
    Slot.fieldNat (i := 2) (h.frame.paAligned p 0 (by decide)) (by decide)
  have pos₃ : (Slot.pa b root 0 + 3).toNat = (Slot.pa b root 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  refine ⟨h.frame,h.separate,?_,shape.has h.space,?_⟩
  · exact keep h.frame h.separate List.mem_cons_self (by omega) (by omega)
      (by intro; omega) (by intro; omega) h.stray
  intro z hit
  obtain ⟨child,away,free,word⟩ := h.children z hit
  have member : z ∈ root :: used := List.mem_cons_of_mem _ hit
  have pos := Claim.flagPos p child.frame
  refine ⟨⟨child.frame,child.distinct,shape.has child.space,?_⟩,away,free,?_⟩
  · obtain ⟨l,level,data⟩ := child.data
    exact ⟨l,keep h.frame h.separate List.mem_cons_self (by omega) (by omega)
        (by intro; omega) (by intro; omega) level,
      keep child.frame away member (by omega) (by omega)
        (fun eq => False.elim (child.distinct eq)) (by intro; omega) data⟩
  intro clear
  exact keep child.frame away member (by omega) (by omega)
    (fun eq => False.elim (child.distinct eq)) (fun eq => False.elim (clear eq)) (word clear)

theorem refill (p : Plan b) (h : Archive b root y used [] m) (shape : Shape m n)
    (outside : ∀ {a q k x}, Slot.Frame b a → Reserve.Away y a →
      (Slot.pa b a 0).toNat ≤ q.toNat → q.toNat + k ≤ (Slot.pa b a 0).toNat + 64 →
      Word m q k x → Word n q k x)
    (apart : ∀ {a}, Reserve.Away y a → Reserve.Away y' a)
    (fresh : ∀ a ∈ xs, ¬ Reserve.Away y a) : Archive b root y' used xs n := by
  have saved := h.copy p shape fun frame away _ lo hi _ _ word =>
    outside frame away lo (by omega) word
  refine ⟨saved.frame,apart saved.separate,saved.stray,saved.space,?_⟩
  intro z hit
  obtain ⟨child,away,_,word⟩ := saved.children z hit
  exact ⟨child,apart away,fun mem => fresh z mem away,word⟩

theorem below (h : Archive b root y used pending m held) (p : Plan b) (w : Writes m n q k)
    (low : q.toNat + k ≤ Input.Tail.apPA.toNat) : Archive b root y used pending n held :=
  h.copy p w.toShape fun frame _ _ lo _ _ _ word =>
    w.keep word (.inl (Nat.le_trans low (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo)))

theorem stack (h : Archive b root y used pending m held) (p : Plan b) (w : Writes m n q k)
    (low : q.toNat + k ≤ initRoPA.toNat) : Archive b root y used pending n held :=
  h.below p w (Nat.le_trans low (by decide +kernel))

end Archive
end M0.Runtime.Kspace.Table.Cached
