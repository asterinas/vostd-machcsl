import M0.Runtime.Kspace.Table.Boot.Publish
import M0.Runtime.Kspace.Table.DirectMap.Replace.Return.Spec

/-! The six saved words in replace_cur_entry lie above the entry,
result and encoder scratch area. None of these writes reach the
caller's saved registers, even when the new leaf changes the PTE. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w z y : State} {r : FreeRAM}
    {a word limit old : PAddr} {x : BitVec 32} {d i : Nat} {n : BitVec 16}

theorem aboveAfterWrite (p : Plan b) (room : Cursor.Room d) (lower : 320 ≤ d)
    (frame : Slot.Frame b a)
    (vacant : Vacant.Post b u v a d limit old n) (item : Item.Post v w d limit)
    (done : PageEntry.Post w z 0 (Leaf.byte word)) (address : Address.Post z y a i)
    {q : PAddr} {k : Nat} {x : BitVec (8*k)} (oldWord : Word u.mem q k x)
    (lo : initStackPA.toNat + (DirectMap.Replace.depth d + 48) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Word y.mem q k x := by
  obtain ⟨_,setup,count⟩ := vacant
  have layout : Setup.Layout d := ⟨room,setup.lower⟩
  have base : (physical (Setup.sp d + 8)).toNat =
      initStackPA.toNat + (Setup.depth d + 8) := (layout.localRoom.slot 8).2
  have copied := Return.copyAt room setup count item done
  have loc := Count.resultAt room setup.lower
  have earlier : Setup.depth d ≤ DirectMap.Replace.depth d := by
    unfold Setup.depth DirectMap.Replace.depth
    omega
  have pushed := setup.above room oldWord (by omega)
  have counted := count.stack p frame pushed (.inl (by omega)) hi
  have filled := item.writes.keep counted (.inl (by omega))
  have encoded := DirectMap.PTE.Encode.preserves room lower item done filled (by omega)
  exact address.writes.keep encoded (.inl (by omega))

theorem savedAfterWrite (p : Plan b) (room : Cursor.Room d) (lower : 320 ≤ d)
    (frame : Slot.Frame b a) (prior : DirectMap.Replace.Post s u a d limit old)
    (vacant : Vacant.Post b u v a d limit old n) (item : Item.Post v w d limit)
    (done : PageEntry.Post w z 0 (Leaf.byte word)) (address : Address.Post z y a i) :
    DirectMap.Replace.Prologue.Saved (DirectMap.Replace.depth d) s.regs y.mem := by
  have area := DirectMap.Replace.Prologue.area (DirectMap.Replace.layout room prior.lower)
  have start : (physical (Setup.parent d + 48)).toNat =
      initStackPA.toNat + (DirectMap.Replace.depth d + 48) := area.start
  have upper := (Count.parentRoom room (by omega)).upper
  intro c hit
  have range : (physical (Setup.parent d + 48)).toNat ≤
      (physical (Setup.parent d + c.2.signExtend 64)).toNat ∧
      (physical (Setup.parent d + c.2.signExtend 64)).toNat + 8 ≤
        (physical (Setup.parent d + 48)).toNat + 48 :=
    of_decide_eq_true (List.all_eq_true.mp area.bounds _ (List.mem_map_of_mem hit))
  have before : PadIntegral.Read imageBank u.mem (Setup.parent d + c.2.signExtend 64) 8
      (s.regs.get c.1) := prior.saved c hit
  have retained := aboveAfterWrite p room lower frame vacant item done address before.2
    (by omega) (by omega)
  exact ⟨before.1,retained⟩

theorem Published.returnReady (h : Published img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    DirectMap.Replace.Return.Ready t s.regs cursorDepth := by
  obtain ⟨_,_,_,_,_,stack,receiver,_⟩ := h.fields p cov small
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_,_,prior,vacant,item⟩,done⟩,address⟩,back,tag⟩ := h
  have initial := (seen.vacant p cov small).1.stack
  have frame := seen.firstFrame p cov small
  have save := savedAfterWrite p cursorRoom (by decide +kernel) frame prior vacant item done address
  refine ⟨cursorRoom,by decide +kernel,stack,initial,receiver,tag,?_,?_⟩
  · rw [back.mem]; exact save
  rw [back.mem]
  exact fun ok => address.writes.has (done.writes.has (item.space ok))

end M0.Runtime.Kspace.Table.Boot
