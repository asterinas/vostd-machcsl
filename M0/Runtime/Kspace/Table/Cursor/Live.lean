import M0.Runtime.Kspace.Table.Cursor.Node
import M0.Runtime.Kspace.Table.Cached.Close
import M0.Runtime.Kspace.Table.Lock.Field

/-! Disjoint byte ownership relates the post-unlock byte read to a
subsequent LR.W. High bytes may belong to unrelated metadata. Every
installed child remains available, not just the cursor's first target. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Pool.Transfer.Pools (View)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {b : BootConfig} {m : Memory} {root a q : PAddr} {y : View}
    {used pending : List PAddr} {l : BitVec 8} {x : BitVec 32} {n : BitVec 16}
    {regs : RegMap} {t : State} {img : Image} {inv : Cached.Inventory} {history : Refill.History}

theorem Cursor.stray : ∀ l : BitVec 8, nthByte (n := 4) (AllocEntry.Claimed.data l) 2 = 0 :=
  by decide +kernel

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Cursor.lockWord (free : Word m q 1 0) (space : Has m q 4) :
    owns (GF := GF) m ⊢ ⌜∃ v : BitVec 32, Word m q 4 v ∧ v &&& 255 = 0⌝ := by
  obtain ⟨v,word⟩ := space
  iintro Hm
  ihave %byte := Segment.subword (GF := GF) (i := 0) (p := q) word rfl (by decide) $$ Hm
  ipureintro
  exact ⟨v,word,Lock.lowMask (congrArg Prod.fst (Option.some.inj (byte.symm.trans free)))⟩

theorem Cursor.headerBytes (p : Plan b) (frame : Slot.Frame b a)
    (data : Word m (Slot.pa b a 0) 4 (AllocEntry.Claimed.data l))
    : owns (GF := GF) m ⊢ ⌜Word m (Slot.pa b a 0 + 2) 1 0 ∧
      Word m (Slot.pa b a 0 + 3) 1 (l-1)⌝ := by
  have spare := Segment.subword (GF := GF) (i := 2) data
    (Slot.fieldNat (i := 2) (frame.paAligned p _ (by decide)) (by decide)) (by decide)
  have order := Segment.subword (GF := GF) (i := 3) data
    (Slot.fieldNat (i := 3) (frame.paAligned p _ (by decide)) (by decide)) (by decide)
  rw [Cursor.stray] at spare
  rw [AllocEntry.Claimed.levelByte] at order
  iintro Hm
  ihave %alive := spare $$ Hm
  ihave %rank := order $$ Hm
  ipureintro
  exact ⟨alive,rank⟩

theorem Cursor.nodeOfHeader (p : Plan b) (frame : Slot.Frame b a)
    (data : Word m (Slot.pa b a 0) 4 (AllocEntry.Claimed.data l))
    (space : Has m (Claim.flag b a) 4) (clear : Word m (Claim.flag b a) 1 0) :
    owns (GF := GF) m ⊢ ⌜Cursor.Node b m a (l-1)⌝ := by
  iintro Hm
  ihave %header := Cursor.headerBytes p frame data $$ Hm
  ihave %word := Cursor.lockWord (GF := GF) clear space $$ Hm
  ipureintro
  exact ⟨frame,header.1,header.2,word⟩

theorem Cached.Archive.node (h : Cached.Archive b root y used pending m)
    (p : Plan b) (level : Word m (Slot.pa b root 0 + 3) 1 l) (hit : a ∈ used) :
    owns (GF := GF) m ⊢ ⌜Cursor.Node b m a (l-1)⌝ := by
  obtain ⟨child,_,_,clear⟩ := h.children a hit
  obtain ⟨k,old,data⟩ := child.data
  have same : k = l := congrArg Prod.fst (Option.some.inj (old.symm.trans level))
  subst k
  exact Cursor.nodeOfHeader p child.frame data child.space (clear (by simp))

theorem Cached.Closed.node (h : Cached.Closed img b regs t root x l n inv y history) :
    owns (GF := GF) t.mem ⊢ ⌜Cursor.Node b t.mem root l⌝ := by
  obtain ⟨s,left⟩ := h.trace
  iintro Hm
  ihave %word := Cursor.lockWord (GF := GF) left.unlocked h.archive.space $$ Hm
  ipureintro
  exact ⟨h.frame,h.archive.stray,h.level,word⟩

end M0.Runtime.Kspace.Table
