import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk.Spec

/-! At the allocation call the parent pointer addresses the selected
guard in the cursor. Both preceding stack writes lie below that guard
and below the level byte used by alloc_entry. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

variable {va : PAddr}

theorem indirect (p : Plan b) (h : Vacant b s child l va)
    (visit : Down.PostAt s u child cursorDepth l (slot (.large l) va))
    (out : Vacancy.Post u v entrySP (Check.guardAt (.large l) cursorDepth)
      (slot (.large l) va) 0) :
    AllocEntry.Indirect b v child callDepth entrySP (Attach.refPtr l) 0 l.level := by
  have edit := callRoom.writes v
  have space : Walk.StackSpace u.mem := by rw [visit.mem]; exact h.space
  have level : Word u.mem (Slot.pa b child 0 + 3) 1 l.level := by rw [visit.mem]; exact h.level
  have ptr : PadIntegral.Read imageBank u.mem (Attach.refPtr l) 8 (Slot.va child 0) := by
    rw [visit.mem]
    exact h.ready.guard.descriptor
  have at3 : (Slot.pa b child 0 + 3).toNat = (Slot.pa b child 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  have top := h.frame.afterDataAt p 0 (by decide)
  have below := Cursor.Dfs.Root.stackBelow
  have sep : (physical entrySP).toNat + 24 ≤ initStackPA.toNat + initStackSize := by decide +kernel
  refine ⟨out.stack,out.arg,callRoom,fun hit => out.writes.has (space hit),h.frame,
    out.writes.keep level (.inl (by omega)),
    ⟨out.parent.1,edit.keep out.parent.2 (.inl ?_)⟩,
    ⟨ptr.1,edit.keep (out.writes.keep ptr.2 (.inl ?_)) (.inl ?_)⟩,
    ⟨out.pte.1,edit.keep out.pte.2 (.inl ?_)⟩⟩
  all_goals first | decide +kernel | cases l <;> decide +kernel

theorem Found.writes (h : Found b s v child l va) :
    Writes s.mem v.mem (physical entrySP) 24 := by
  obtain ⟨_,visit,out,_⟩ := h.trace
  rw [← visit.mem]
  exact out.writes

theorem Found.gp (h : Found b s v child l va) :
    v.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,visit,out,_⟩ := h.trace
  exact (out.keeps 3 (by decide)).trans (visit.keeps 3 (by decide))

theorem Found.arguments (h : Found b s v child l va) :
    v.regs.get 11 = s.regs.get 18 ∧ v.regs.get 12 = s.regs.get 19 ∧
      v.regs.get 1 = Vacancy.resumePC ∧ Walk.StackSpace v.mem := by
  obtain ⟨_,visit,out,call⟩ := h.trace
  exact ⟨out.token.trans (visit.keeps 18 (by decide)),
    out.location.trans (visit.keeps 19 (by decide)),out.ra,call.space⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk
