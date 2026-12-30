import M0.Runtime.Kspace.Table.Cursor.Find.Page
import M0.Runtime.Kspace.Table.Boot.Cursor

/-! The first cache hit returns the physical neighbour of the root.
Later refills cannot change this pointer. No comparison of the full
computed cache history is required to determine the cursor target. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Replenish.Cycle (RootPage Installed Output)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {img : Image} {b : BootConfig} {t : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {out : Output}

theorem neighbour (h : Installed b a 263 (linked a) (inventory b r a) out)
    (page : RootPage b a r out) : page.child 0 = a + 4096 := by
  obtain ⟨xs,_,_,used,_⟩ := h
  have same : out.children = Cached.pending a ++ xs := by
    rw [Replenish.Cycle.Output.children,used,List.reverse_append,List.reverse_reverse]
    simp only [inventory,Cached.finish,Cached.initial,List.append_nil,List.reverse_reverse]
  have head : out.children[0]? = some (a + 4096) := by
    rw [same,BitVec.add_comm]
    kernel_rfl
  exact Option.some.inj ((page.lookup 0).symm.trans head)

theorem Completed.lookup (h : Completed img b t r a x) :
    Cursor.Find.Lookup b.ram a (a + 4096) (result b r a).page := by
  obtain ⟨_,_,_,closed,installed,page⟩ := h
  have record := Cursor.Find.Lookup.ofPage page closed.mapped
  rw [neighbour installed page] at record
  exact record

end M0.Runtime.Kspace.Table.Boot
