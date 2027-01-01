import M0.Runtime.Kspace.Table.Boot.Install.Return
import M0.Runtime.Kspace.Table.DirectMap.Enter.Frame

/-! The vacant-entry result is confined to eight bytes below the
mapping frame's twelve spills. Preserve the caller's cursor and
saved registers for any installed physical page and slot. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE
open Report (Word)
open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {exec : Bool}
variable {b : BootConfig} {s t u v w z y j src : State}
    {a word limit old q pa va : PAddr} {d i k idx : Nat} {n : BitVec 16} {l : DirectMap.Page}

theorem resultLocation (room : Cursor.Room d) (lower : 160 ≤ d) :
    (physical (DirectMap.Enter.sp d + 24)).toNat = initStackPA.toNat + (d-160+24) := by
  have parent : Cursor.Room (d-160) := by
    obtain ⟨a,b⟩ := room
    constructor <;> omega
  exact (parent.slot 24).2

theorem aboveAfterReturn (p : Plan b) (room : Cursor.Room d) (lower : 320 ≤ d)
    (frame : Slot.Frame b a)
    (prior : Writes s.mem u.mem (DirectMap.Replace.Pass.base (DirectMap.Replace.depth d)) 72)
    (vacant : Vacant.Post b u v a d l old n idx)
    (item : Item.Post v w d l pa exec)
    (done : PageEntry.Post w z pa (Leaf.byte word) exec) (address : Address.Post z y a i)
    (restored : t.mem = y.mem) (out : DirectMap.Replace.Return.Post t j s.regs d)
    {x : BitVec (8*k)} (oldWord : Word s.mem q k x)
    (lo : initStackPA.toNat + (d-160+32) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Word j.mem q k x := by
  have loc := resultLocation room (by omega)
  have base : (physical (Stack.addr (DirectMap.Replace.depth d) + 24)).toNat =
      initStackPA.toNat + (DirectMap.Replace.depth d + 24) :=
    ((Count.parentRoom room (by omega)).slot 24).2
  have bound : DirectMap.Replace.depth d + 96 = d - 160 := by
    unfold DirectMap.Replace.depth
    omega
  change Writes s.mem u.mem (physical (Stack.addr (DirectMap.Replace.depth d) + 24)) 72 at prior
  have stored := prior.keep oldWord (.inl (by omega))
  have keep := aboveAfterWrite p room lower frame vacant item done address stored (by omega) hi
  apply out.writes.keep _ (.inl (by omega))
  rw [restored]
  exact keep

namespace Install.Insert.Post

variable (h : Install.Insert.Post b u t a l pa word i n exec)
    (p : Plan b) (frame : Slot.Frame b a)
    (edits : Writes s.mem u.mem (DirectMap.Replace.Pass.base (DirectMap.Replace.depth cursorDepth)) 72)
    (restored : v.mem = t.mem) (out : DirectMap.Replace.Return.Post v j s.regs cursorDepth)
include h p frame edits restored out

theorem aboveAfterReturn {val : BitVec (8*k)} (oldWord : Word s.mem q k val)
    (lo : initStackPA.toNat + (cursorDepth-160+32) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Word j.mem q k val := by
  obtain ⟨_,⟨_,⟨_,vacant,item⟩,done⟩,address⟩ := h
  exact Boot.aboveAfterReturn p cursorRoom (by decide +kernel) frame edits vacant item
    done address restored out oldWord lo hi

theorem savedAfterReturn {r : RegMap} (saved : DirectMap.Enter.Saved cursorDepth r s.mem) :
    DirectMap.Enter.Saved cursorDepth r j.mem := by
  have area : Pool.Transfer.Slots.Area (cursorDepth-160) 64 96 DirectMap.Enter.slots :=
    Pool.Transfer.Slots.area _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  have start : (physical (DirectMap.Enter.sp cursorDepth + 64)).toNat =
      initStackPA.toNat + (cursorDepth-160+64) := area.start
  have high := cursorRoom.upper
  intro c hit
  have range : (physical (DirectMap.Enter.sp cursorDepth + 64)).toNat ≤
      (physical (DirectMap.Enter.sp cursorDepth + c.2.signExtend 64)).toNat ∧
      (physical (DirectMap.Enter.sp cursorDepth + c.2.signExtend 64)).toNat + 8 ≤
        (physical (DirectMap.Enter.sp cursorDepth + 64)).toNat + 96 :=
    of_decide_eq_true (List.all_eq_true.mp area.bounds _ (List.mem_map_of_mem hit))
  have slot := saved c hit
  exact ⟨slot.1,h.aboveAfterReturn p frame edits restored out slot.2 (by omega) (by omega)⟩

end Install.Insert.Post

namespace Install.Post

variable (h : Install.Post b s t a pa word i n)
    (p : Plan b) (frame : Slot.Frame b a) (restored : v.mem = t.mem)
    (out : DirectMap.Replace.Return.Post v j s.regs cursorDepth)
include h p frame restored out

theorem aboveAfterReturn {val : BitVec (8*k)} (oldWord : Word s.mem q k val)
    (lo : initStackPA.toNat + (cursorDepth-160+32) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Word j.mem q k val := by
  obtain ⟨_,prior,write⟩ := h.splitCall
  exact write.aboveAfterReturn p frame prior.writes restored out oldWord lo hi

variable (enter : DirectMap.Enter.Post src u a cursorDepth b.limit pa) (before : s.mem = u.mem)
include enter before

theorem objectAfterReturn :
    Cursor.New.Return.Object j.mem a b.limit cursorDepth (Stack.addr cursorDepth + 48) (direct pa) := by
  apply enter.object.keep
  intro off sz val bound oldWord
  have high := cursorRoom.upper
  have pos : (physical (Stack.addr cursorDepth + 48 + BitVec.ofNat 64 off)).toNat =
      initStackPA.toNat + (cursorDepth + 48 + off) := by
    rw [show Stack.addr cursorDepth + 48 = Stack.addr (cursorDepth + 48)
      from Stack.plus cursorDepth 48,Stack.plus]
    exact (byte _ (by omega)).2.2
  rw [← before] at oldWord
  exact h.aboveAfterReturn p frame restored out oldWord (by omega) (by omega)

theorem savedAfterReturn : DirectMap.Enter.Saved cursorDepth src.regs j.mem := by
  obtain ⟨_,prior,write⟩ := h.splitCall
  exact write.savedAfterReturn p frame prior.writes restored out (by rw [before]; exact enter.saved)

end Install.Post
end M0.Runtime.Kspace.Table.Boot
