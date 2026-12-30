import M0.Runtime.Kspace.Table.Boot.AfterWrite
import M0.Runtime.Kspace.Table.Boot.Install.Restore

/-! The vacant-entry return value occupies eight bytes in the
caller's scratch area. Both descriptor counters, the cursor object,
its lock and all twelve spills of the mapping function survive. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t j : State} {r : FreeRAM}
    {a word q : PAddr} {x : BitVec 32} {k : Nat}

namespace Published

variable (h : Published img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (out : DirectMap.Replace.Return.Post t j s.regs cursorDepth)
include h p cov small

private theorem firstCall :
    ∃ src u v, AtMap img b src r a x ∧
      DirectMap.Enter.Post src u (a+4096) cursorDepth b.limit ∧ s.mem = u.mem ∧
      Slot.Frame b (a+4096) ∧ Install.Post b s v (a+4096) 0 word 0 0 ∧ t.mem = v.mem := by
  obtain ⟨_,v,_,installed,back⟩ := h.install small
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := h
  have frame := seen.firstFrame p cov small
  obtain ⟨src,map,u,_,enter,test,branch⟩ := seen
  rw [Cursor.Find.chosen,small] at enter
  exact ⟨src,u,v,map,enter,branch.mem.trans test.mem,frame,installed,back.mem⟩

include out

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
  obtain ⟨_,_,_,_,_,_,frame,installed,restored⟩ := h.firstCall p cov small
  exact installed.aboveAfterReturn p frame restored out oldWord lo hi

theorem object :
    Cursor.New.Return.Object j.mem (a+4096) b.limit cursorDepth (Stack.addr cursorDepth + 48) := by
  obtain ⟨_,_,_,_,enter,before,frame,installed,restored⟩ := h.firstCall p cov small
  exact installed.objectAfterReturn p frame restored out enter before

theorem saved :
    ∃ v, AtMap img b v r a x ∧ v.regs.get 2 = Stack.addr cursorDepth ∧
      DirectMap.Enter.Saved cursorDepth v.regs j.mem := by
  obtain ⟨src,_,_,map,enter,before,frame,installed,restored⟩ := h.firstCall p cov small
  exact ⟨src,map,(map.ready p cov).call.stack,
    installed.savedAfterReturn p frame restored out enter before⟩

end Published
end M0.Runtime.Kspace.Table.Boot
