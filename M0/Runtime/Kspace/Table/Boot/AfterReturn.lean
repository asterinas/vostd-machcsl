import M0.Runtime.Kspace.Table.Boot.AfterWrite
import M0.Runtime.Kspace.Table.DirectMap.Enter.Frame

/-! The vacant-entry return value occupies eight bytes in the
caller's scratch area. Both descriptor counters, the cursor object,
its lock and all twelve spills of the mapping function survive. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE
open Report (Word)
open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w z y j : State} {r : FreeRAM}
    {a word limit old q : PAddr} {x : BitVec 32} {d i k : Nat} {n : BitVec 16}

theorem resultLocation (room : Cursor.Room d) (lower : 160 ≤ d) :
    (physical (DirectMap.Enter.sp d + 24)).toNat = initStackPA.toNat + (d-160+24) := by
  have parent : Cursor.Room (d-160) := by
    obtain ⟨a,b⟩ := room
    constructor <;> omega
  exact (parent.slot 24).2

theorem aboveAfterReturn (p : Plan b) (room : Cursor.Room d) (lower : 320 ≤ d)
    (frame : Slot.Frame b a) (prior : DirectMap.Replace.Post s u a d limit old)
    (vacant : Vacant.Post b u v a d limit old n) (item : Item.Post v w d limit)
    (done : PageEntry.Post w z 0 (Leaf.byte word)) (address : Address.Post z y a i)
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
  have stored := prior.writes.keep oldWord (.inl (by omega))
  have keep := aboveAfterWrite p room lower frame vacant item done address stored (by omega) hi
  apply out.writes.keep _ (.inl (by omega))
  rw [restored]
  exact keep

namespace Published

variable (h : Published img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (out : DirectMap.Replace.Return.Post t j s.regs cursorDepth)
include h p cov small out

theorem keep :
    Cursor.Lock.Held b j.mem (a+4096) b.limit ∧
    Word j.mem (Slot.pa b a 0) 2 256 ∧
    Word j.mem (Slot.pa b (a+4096) 0) 2 1 := by
  obtain ⟨held,parent,child,_⟩ := h.fields p cov small
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := id h
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  have low : (physical (DirectMap.Enter.sp cursorDepth + 24)).toNat + 8 ≤
      initStackPA.toNat + initStackSize := by
    rw [resultLocation cursorRoom (by decide +kernel)]
    decide +kernel
  have below := Nat.le_trans low Cursor.Dfs.Root.stackBelow
  exact ⟨held.keep p out.writes low,
    out.writes.keep parent (.inl (Nat.le_trans below (closed.frame.afterDataAt p 0 (by decide)))),
    out.writes.keep child (.inl (Nat.le_trans below (held.frame.afterDataAt p 0 (by decide))))⟩

theorem above {val : BitVec (8*k)} (oldWord : Word s.mem q k val)
    (lo : initStackPA.toNat + (cursorDepth-160+32) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Word j.mem q k val := by
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_,_,prior,vacant,item⟩,done⟩,address⟩,back,_⟩ := h
  exact aboveAfterReturn p cursorRoom (by decide +kernel) (seen.firstFrame p cov small)
    prior vacant item done address back.mem out oldWord lo hi

theorem object :
    Cursor.New.Return.Object j.mem (a+4096) b.limit cursorDepth (Stack.addr cursorDepth + 48) := by
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := id h
  apply (seen.vacant p cov small).1.object.keep
  intro i sz val bound oldWord
  have high := cursorRoom.upper
  have off : (physical (Stack.addr cursorDepth + 48 + BitVec.ofNat 64 i)).toNat =
      initStackPA.toNat + (cursorDepth + 48 + i) := by
    rw [show Stack.addr cursorDepth + 48 = Stack.addr (cursorDepth + 48)
      from Stack.plus cursorDepth 48,Stack.plus]
    exact (byte _ (by omega)).2.2
  exact h.above p cov small out oldWord (by omega) (by omega)

theorem saved :
    ∃ v, AtMap img b v r a x ∧ v.regs.get 2 = Stack.addr cursorDepth ∧
      DirectMap.Enter.Saved cursorDepth v.regs j.mem := by
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := id h
  obtain ⟨v,map,_,_,enter,test,branch⟩ := seen
  have args := (map.ready p cov).call
  refine ⟨v,map,args.stack,?_⟩
  have area := args.area
  have start : (physical (DirectMap.Enter.sp cursorDepth + 64)).toNat =
      initStackPA.toNat + (cursorDepth-160+64) := area.start
  have high := cursorRoom.upper
  intro c hit
  have range : (physical (DirectMap.Enter.sp cursorDepth + 64)).toNat ≤
      (physical (DirectMap.Enter.sp cursorDepth + c.2.signExtend 64)).toNat ∧
      (physical (DirectMap.Enter.sp cursorDepth + c.2.signExtend 64)).toNat + 8 ≤
        (physical (DirectMap.Enter.sp cursorDepth + 64)).toNat + 96 :=
    of_decide_eq_true (List.all_eq_true.mp area.bounds _ (List.mem_map_of_mem hit))
  have oldSave : DirectMap.Enter.Saved cursorDepth v.regs s.mem := by
    rw [branch.mem,test.mem]
    exact enter.saved
  have slot := oldSave c hit
  exact ⟨slot.1,h.above p cov small out slot.2 (by omega) (by omega)⟩

end Published
end M0.Runtime.Kspace.Table.Boot
