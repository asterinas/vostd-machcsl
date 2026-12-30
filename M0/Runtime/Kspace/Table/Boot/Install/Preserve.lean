import M0.Runtime.Kspace.Table.Boot.Install.Finish
import M0.Runtime.Kspace.Table.Boot.Install.Headers
import M0.Runtime.Kspace.Table.Boot.Install.Positioned

/-! The leaf publication updates one descriptor halfword. The returns
and move_forward write only stack bytes. In particular, the next
iteration sees the same extension policy, lock, parent count and
cursor guard, and the incremented child count. -/
namespace M0.Runtime.Kspace.Table.Boot.Install
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Report (Word)
open Cursor.New.Return (Positioned)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {b : BootConfig} {src s t u z : State} {root a pa word : PAddr}
    {i : Nat} {n m : BitVec 16}

theorem Post.keep (post : Post b s t a pa word i n) (p : Plan b) (frame : Slot.Frame b a)
    {q : PAddr} {k : Nat} {val : BitVec (8*k)} (old : Word s.mem q k val)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat)
    (hi : q.toNat + k ≤ Input.Tail.apPA.toNat) : Word t.mem q k val := by
  obtain ⟨_,⟨_,prepared,done⟩,address⟩ := post
  have stored := prepared.keep p frame old lo hi
  obtain ⟨_,_,_,⟨_,setup,count⟩,item⟩ := prepared
  have copied := PTE.Return.copyAt cursorRoom setup count item done
  have encoded := PTE.Encode.preserves cursorRoom (by decide +kernel)
    item done stored (Nat.le_trans (by decide +kernel) lo)
  exact address.writes.keep encoded (.inl (Nat.le_trans (by rw [copied]; decide +kernel) lo))

private theorem enterProtected (p : Plan b)
    (enter : DirectMap.Enter.Post src u a cursorDepth b.limit pa)
    (before : s.mem = u.mem) (held : Cursor.Lock.Held b src.mem a b.limit)
    (frame : Slot.Frame b root) (header : Word src.mem (Slot.pa b root 0) 2 m)
    (isa : PTE.Encode.ISA src.mem word) :
    Cursor.Lock.Held b s.mem a b.limit ∧ Word s.mem (Slot.pa b root 0) 2 m ∧
      PTE.Encode.ISA s.mem word := by
  have pushed := enter.writes
  rw [← before] at pushed
  have low : (physical (DirectMap.Enter.sp cursorDepth)).toNat + 160 ≤
      initStackPA.toNat + initStackSize := by decide +kernel
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))
  exact ⟨held.keep p pushed low,pushed.keep header (.inl (Nat.le_trans low high)),
    isa.stack pushed (by decide +kernel)⟩

theorem enterFields (p : Plan b) (enter : DirectMap.Enter.Post src u a cursorDepth b.limit pa)
    (before : s.mem = u.mem) (held : Cursor.Lock.Held b src.mem a b.limit)
    (child : Word src.mem (Slot.pa b a 0) 2 n) (isa : PTE.Encode.ISA src.mem word) :
    Cursor.Lock.Held b s.mem a b.limit ∧ Word s.mem (Slot.pa b a 0) 2 n ∧
      PTE.Encode.ISA s.mem word :=
  enterProtected p enter before held held.frame child isa

namespace Finished

theorem stackWrites (h : Finished b src s t z a pa i) :
    Writes t.mem z.mem initStackPA initStackSize := by
  obtain ⟨_,v,⟨_,_,_,_,restored,out⟩,tail,moved⟩ := h
  obtain ⟨_,one,two⟩ := moved.edits
  have initial : Writes t.mem v.mem (physical (DirectMap.Enter.sp cursorDepth + 24)) 8 := by
    rw [tail.mem,← restored]
    exact out.writes
  exact ((initial.widen (by decide +kernel) (by decide +kernel)).trans
    (one.widen (by decide +kernel) (by decide +kernel))).trans
    (two.widen (by decide +kernel) (by decide +kernel))

theorem keep (h : Finished b src s t z a pa i) (post : Post b s t a pa word i n)
    (p : Plan b) (frame : Slot.Frame b a)
    {q : PAddr} {k : Nat} {val : BitVec (8*k)} (old : Word s.mem q k val)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat)
    (hi : q.toNat + k ≤ Input.Tail.apPA.toNat) : Word z.mem q k val :=
  h.stackWrites.keep (post.keep p frame old lo hi) (.inl lo)

theorem positioned (h : Finished b src s t z a pa i) (post : Post b s t a pa word i n)
    (p : Plan b) (frame : Slot.Frame b a)
    (cursor : Positioned s.mem a b.limit cursorDepth (Stack.addr cursorDepth + 48) (direct pa)) :
    Positioned z.mem a b.limit cursorDepth (Stack.addr cursorDepth + 48)
      (Forward.advance (direct pa) .third) := by
  obtain ⟨_,v,⟨_,_,_,_,restored,out⟩,tail,moved⟩ := h
  have saved : Positioned v.mem a b.limit cursorDepth (Stack.addr cursorDepth + 48) (direct pa) := by
    rw [tail.mem]
    apply cursor.keep cursorRoom
    intro q k val old lo hi
    exact post.aboveAfterReturn p frame restored out old
      (Nat.le_trans (by decide +kernel) lo) (Nat.le_trans hi (by decide +kernel))
  exact saved.advance cursorRoom moved (by decide +kernel)

theorem retained (h : Finished b src s t z a pa i) (post : Post b s t a pa word i n)
    (p : Plan b) (held : Cursor.Lock.Held b s.mem a b.limit)
    (parent : Slot.Frame b root) (diff : root ≠ a)
    (header : Word s.mem (Slot.pa b root 0) 2 m)
    (isa : PTE.Encode.ISA s.mem word)
    (cursor : Positioned s.mem a b.limit cursorDepth (Stack.addr cursorDepth + 48) (direct pa)) :
    Cursor.Lock.Held b z.mem a b.limit ∧ Word z.mem (Slot.pa b root 0) 2 m ∧
      Word z.mem (Slot.pa b a 0) 2 (n+1) ∧ PTE.Encode.ISA z.mem word ∧
      Positioned z.mem a b.limit cursorDepth (Stack.addr cursorDepth + 48)
        (Forward.advance (direct pa) .third) := by
  obtain ⟨lock,top,sub⟩ := post.headers p held parent diff header
  have saved := h.stackWrites
  have high {q} (f : Slot.Frame b q) :=
    Nat.le_trans Cursor.Dfs.Root.stackBelow (f.afterDataAt p 0 (by decide))
  exact ⟨lock.keep p saved (Nat.le_refl _),saved.keep top (.inl (high parent)),
    saved.keep sub (.inl (high held.frame)),
    ⟨h.keep post p held.frame isa.armed (by decide +kernel) (by decide +kernel),
      h.keep post p held.frame isa.mask (by decide +kernel) (by decide +kernel)⟩,
    h.positioned post p held.frame cursor⟩

theorem retainedFromEntry (h : Finished b src s t z a pa i) (post : Post b s t a pa word i n)
    (p : Plan b) (enter : DirectMap.Enter.Post src u a cursorDepth b.limit pa)
    (before : s.mem = u.mem) (held : Cursor.Lock.Held b src.mem a b.limit)
    (parent : Slot.Frame b root) (diff : root ≠ a)
    (header : Word src.mem (Slot.pa b root 0) 2 m)
    (isa : PTE.Encode.ISA src.mem word)
    (cursor : Positioned src.mem a b.limit cursorDepth (Stack.addr cursorDepth + 48) (direct pa)) :
    Cursor.Lock.Held b z.mem a b.limit ∧ Word z.mem (Slot.pa b root 0) 2 m ∧
      Word z.mem (Slot.pa b a 0) 2 (n+1) ∧ PTE.Encode.ISA z.mem word ∧
      Positioned z.mem a b.limit cursorDepth (Stack.addr cursorDepth + 48)
        (Forward.advance (direct pa) .third) := by
  have pushed := enter.writes
  rw [← before] at pushed
  obtain ⟨lock,top,mask⟩ := enterProtected p enter before held parent header isa
  refine h.retained post p lock parent diff top mask ?_
  apply cursor.keep cursorRoom
  intro q k val old lo _
  exact pushed.keep old (.inl (Nat.le_trans (by decide +kernel) lo))

end Finished
end M0.Runtime.Kspace.Table.Boot.Install
