import M0.Runtime.Kspace.Table.Boot.FirstMapping
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Link

/-! The cursor's live VA occupies bytes 80 to 87. The range endpoints,
both levels, the selected guard and even unused payload words survive
the link spill, cursor update and the next mapping argument stores. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (Read)
open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace Cursor.New.Return

variable {s t : State} {m n : Memory} {a limit base va sp : PAddr} {d : Nat}

/-- Reuse the constructor's object for every field outside the VA slot.
Keep the actual payloads of the inactive guards, including their padding. -/
structure Positioned (m : Memory) (a limit : PAddr) (d : Nat) (base va : PAddr) : Prop where
  start : Read imageBank m (base + 80) 8 va
  frame : ∃ original, Object original a limit d base ∧
    ∀ (i : Nat) {sz : Nat} {x : BitVec (8*sz)}, i+sz ≤ 106 → (i+sz ≤ 80 ∨ 88 ≤ i) →
      Report.Word original (physical (base + BitVec.ofNat 64 i)) sz x →
      Report.Word m (physical (base + BitVec.ofNat 64 i)) sz x

theorem Object.initial (obj : Object m a limit d base) :
    Positioned m a limit d base (direct 0) :=
  ⟨obj.start,m,obj,fun _ _ _ _ _ read => read⟩

namespace Positioned

section Fields
variable (obj : Positioned m a limit d base va)
include obj

theorem object : Object m a limit d base va := by
  obtain ⟨_,h,read⟩ := obj.frame
  exact h.update obj.start read

theorem update {nextVA : PAddr} (value : Read imageBank n (base + 80) 8 nextVA)
    (preserve : ∀ (i : Nat) {sz : Nat} {x : BitVec (8*sz)}, i+sz ≤ 106 → (i+sz ≤ 80 ∨ 88 ≤ i) →
      Report.Word m (physical (base + BitVec.ofNat 64 i)) sz x →
      Report.Word n (physical (base + BitVec.ofNat 64 i)) sz x) :
    Positioned n a limit d base nextVA := by
  obtain ⟨original,h,read⟩ := obj.frame
  refine ⟨value,original,h,?_⟩
  intro i sz x bound outside word
  exact preserve i bound outside (read i bound outside word)

end Fields

private theorem offset (room : Cursor.Room d) (i : Nat) (bound : i ≤ 106 := by decide) :
    (physical (Stack.addr d + 48 + BitVec.ofNat 64 i)).toNat = initStackPA.toNat + (d+48 + i) := by
  rw [show Stack.addr d + 48 = Stack.addr (d+48) from Stack.plus d 48,Stack.plus]
  have := room.upper
  exact (byte _ (by omega)).2.2

theorem advance {l : Cursor.Dfs.Start.Depth}
    (obj : Positioned s.mem a limit d (Stack.addr d + 48) va) (room : Cursor.Room d)
    (post : DirectMap.Forward.Post s t (Stack.addr d + 48) sp va l)
    (spill : apart (physical (sp + (-8))) 8 (physical (Stack.addr d + 48)) 106) :
    Positioned t.mem a limit d (Stack.addr d + 48) (DirectMap.Forward.advance va l) := by
  obtain ⟨_,one,two⟩ := post.edits
  apply obj.update post.value
  intro i sz x bound outside word
  have atBase : (physical (Stack.addr d + 48)).toNat = initStackPA.toNat + (d+48) :=
    (room.slot 48).2
  have atVA : (physical (Stack.addr d + 48 + 80)).toNat = initStackPA.toNat + (d+48+80) :=
    offset room 80
  have atWord := offset room i (by omega)
  refine two.keep (one.keep word ?_) ?_
  all_goals unfold apart at *; omega

theorem afterInvoke {pa target remaining : PAddr} {l : DirectMap.Page}
    (obj : Positioned s.mem a limit d (Stack.addr d + 48) va) (room : Cursor.Room d)
    (post : DirectMap.Invoke.Next.Post s t d pa target remaining l) :
    Positioned t.mem a limit d (Stack.addr d + 48) va := by
  have at208 : (physical (Stack.addr d + 208)).toNat = initStackPA.toNat + (d+208) :=
    (room.slot 208).2
  have atVA : (physical (Stack.addr d + 48 + 80)).toNat = initStackPA.toNat + (d+48+80) :=
    offset room 80
  apply obj.update ⟨obj.start.1,post.writes.keep obj.start.2 (.inr (by omega))⟩
  intro i sz x bound _ word
  have atWord := offset room i (by omega)
  exact post.writes.keep word (.inr (by omega))

end Positioned
end Cursor.New.Return

namespace DirectMap.Invoke.Next.Post

variable {b : BootConfig} {s t : State} {d : Nat} {pa target remaining : PAddr}
    {l : Page} {root a limit word : PAddr} {x y : BitVec 16}

theorem stackEnd (room : Cursor.Room d) :
    (physical (Stack.addr d + 208)).toNat + 16 ≤ initStackPA.toNat + initStackSize := by
  have start : (physical (Stack.addr d + 208)).toNat = initStackPA.toNat + (d+208) :=
    (room.slot 208).2
  have high := room.upper
  omega

theorem keep {q : PAddr} {k : Nat} {value : BitVec (8*k)}
    (post : Post s t d pa target remaining l) (room : Cursor.Room d)
    (prev : Report.Word s.mem q k value)
    (above : initStackPA.toNat + initStackSize ≤ q.toNat) : Report.Word t.mem q k value :=
  post.writes.keep prev (.inl (Nat.le_trans (stackEnd room) above))

theorem isa (post : Post s t d pa target remaining l) (room : Cursor.Room d)
    (cell : PTE.Encode.ISA s.mem word) : PTE.Encode.ISA t.mem word :=
  ⟨post.keep room cell.armed (by decide +kernel),post.keep room cell.mask (by decide +kernel)⟩

theorem metadata (post : Post s t d pa target remaining l) (room : Cursor.Room d)
    (p : Plan b) (frame : Slot.Frame b root) (held : Cursor.Lock.Held b s.mem a limit)
    (parent : Report.Word s.mem (Slot.pa b root 0) 2 x)
    (child : Report.Word s.mem (Slot.pa b a 0) 2 y) :
    Cursor.Lock.Held b t.mem a limit ∧
    Report.Word t.mem (Slot.pa b root 0) 2 x ∧ Report.Word t.mem (Slot.pa b a 0) 2 y :=
  ⟨held.keep p post.writes (stackEnd room),
   post.keep room parent (Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))),
   post.keep room child (Nat.le_trans Cursor.Dfs.Root.stackBelow (held.frame.afterDataAt p 0 (by decide)))⟩

end DirectMap.Invoke.Next.Post

namespace Boot

theorem FirstMapping.cursor {img : Image} {b : BootConfig} {s t : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32} (h : FirstMapping img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.New.Return.Positioned t.mem (a+4096) b.limit cursorDepth
      (Stack.addr cursorDepth + 48) (direct (2^30)) := by
  obtain ⟨_,prior,post⟩ := h
  obtain ⟨_,_,_,obj,_⟩ := prior.fields p cov small
  have moved := obj.initial.advance cursorRoom post (.inl (by decide +kernel))
  rw [DirectMap.Forward.directStart] at moved
  exact moved

end Boot
end M0.Runtime.Kspace.Table
