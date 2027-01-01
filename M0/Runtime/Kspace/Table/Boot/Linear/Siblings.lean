import M0.Runtime.Kspace.Table.Boot.FirstMapping
import M0.Runtime.Kspace.Table.AllocEntry.Success.Bounds

/-! The constructor fills 256 root slots. A store into one child must
preserve the other descriptors, even when they share a metadata page.
Keep the original four-byte data word until ownership is available to
justify the narrower reads. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {img : Image} {b : BootConfig} {src s t z : State} {r : FreeRAM}
    {a c target word pa q : PAddr} {x : BitVec 32} {m n u : Memory} {i k : Nat}

namespace Linear

def Retains (b : BootConfig) (m m' : Memory) (a : PAddr) :=
  ∀ {loc width value}, Word m loc width value → (Slot.pa b a 0).toNat ≤ loc.toNat →
    loc.toNat + width ≤ (Slot.pa b a 0).toNat + 8 → Word m' loc width value

structure IdleChild (b : BootConfig) (m : Memory) (c : PAddr) : Prop where
  frame : Slot.Frame b c
  data : Word m (Slot.pa b c 0) 4 (AllocEntry.Claimed.data 4)
  space : Has m (Table.Claim.flag b c) 4
  clear : Word m (Table.Claim.flag b c) 1 0
  mapped : Memset.Region b.ram c 4096

theorem IdleChild.transfer (h : IdleChild b m c) (p : Plan b)
    (keep : Retains b m n c) : IdleChild b n c := by
  obtain ⟨v,word⟩ := h.space
  have off := Table.Claim.flagPos p h.frame
  exact ⟨h.frame,keep h.data (Nat.le_refl _) (by omega),⟨v,keep word (by omega) (by omega)⟩,
    keep h.clear (by omega) (by omega),h.mapped⟩

theorem IdleChild.below (h : IdleChild b m c) (p : Plan b) (edit : Writes m n q k)
    (low : q.toNat+k ≤ Input.Tail.apPA.toNat := by decide +kernel) : IdleChild b n c := by
  apply h.transfer p
  intro addr width val old lo _
  exact edit.keep old (.inl (Nat.le_trans low (Nat.le_trans (h.frame.afterDataAt p 0 (by decide)) lo)))

theorem IdleChild.descriptor (h : IdleChild b m c) (p : Plan b) (frame : Slot.Frame b target)
    (diff : c ≠ target) (edit : Writes m n q k)
    (lo : (Slot.pa b target 0).toNat ≤ q.toNat) (hi : q.toNat+k ≤ (Slot.pa b target 0).toNat + 64) :
    IdleChild b n c := by
  have gap := AllocEntry.Success.slotsApart p h.frame frame (Ne.symm diff)
  apply h.transfer p
  intro addr width val old low high
  exact edit.keep old (by unfold apart at gap ⊢; omega)

/-- A generic loop may start after construction. It only has to
preserve the nodes already present at its own entry. -/
def PreservesSiblings (b : BootConfig) (m n : Memory) (a : PAddr) :=
  ∀ {c}, c ≠ a+4096 → IdleChild b m c → IdleChild b n c

/-- The remaining allocator entries cannot alias any installed sibling. -/
def Siblings (b : BootConfig) (m : Memory) (r : FreeRAM) (a : PAddr) :=
  ∀ c ∈ (result b r a).cache.used, c ≠ a+4096 →
    c ∉ (result b r a).cache.pending ∧ IdleChild b m c

theorem Siblings.after (h : Siblings b m r a) (keep : PreservesSiblings b m n a) :
    Siblings b n r a := by
  intro c hit diff
  obtain ⟨fresh,node⟩ := h c hit diff
  exact ⟨fresh,keep diff node⟩

theorem Siblings.below (h : Siblings b m r a) (p : Plan b) (edit : Writes m n q k)
    (low : q.toNat+k ≤ Input.Tail.apPA.toNat := by decide +kernel) : Siblings b n r a :=
  h.after (fun _ node => node.below p edit low)

theorem Siblings.pending (h : Siblings b m r a) (p : Plan b)
    (active : target ∈ (result b r a).cache.pending)
    (keep : ∀ {c}, Slot.Frame b c → target ≠ c → Retains b m n c) :
    Siblings b n r a := by
  intro c hit diff
  obtain ⟨fresh,node⟩ := h c hit diff
  exact ⟨fresh,node.transfer p (keep node.frame (fun eq => fresh (eq ▸ active)))⟩

end Linear

open Linear (IdleChild Siblings)

theorem Inspected.siblings (h : Inspected img b s r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Siblings b s.mem r a := by
  obtain ⟨_,⟨_,_,_,closed,_,page⟩,_,_,_,_,one,two,three,four,five⟩ := h.edits small
  obtain ⟨active,_⟩ := closed.archive.children _ (h.vacant p cov small).2.2
  intro c hit diff
  obtain ⟨child,_,fresh,clear⟩ := closed.archive.children c hit
  obtain ⟨l,level,data⟩ := child.data
  have eq : l = 4 := congrArg Prod.fst (Option.some.inj (level.symm.trans closed.level))
  subst l
  have old : IdleChild b _ c := ⟨child.frame,data,child.space,clear (by simp),
    (page.pages.page c (List.mem_reverse.mpr hit)).1.2.1⟩
  have saved := ((old.below p one).below p two).below p three
  have pos := Cursor.Lock.fieldAt p active.frame
  exact ⟨fresh,(saved.descriptor p active.frame diff four (by omega) (by omega)).below p five⟩

theorem Install.Finished.sibling {count : BitVec 16} (h : Install.Finished b src s t z target pa i)
    (post : Install.Post b s t target pa word i count) (p : Plan b) (frame : Slot.Frame b target)
    (diff : c ≠ target) (node : IdleChild b s.mem c) : IdleChild b z.mem c := by
  obtain ⟨_,prior,write⟩ := post.splitCall
  obtain ⟨_,_,before,inc,after,_⟩ := write.edits p frame
  have prev := (node.below p prior.writes).below p before
  have saved := prev.descriptor p frame diff inc (Nat.le_refl _) (by omega)
  exact (saved.below p after).below p h.stackWrites

end M0.Runtime.Kspace.Table.Boot
