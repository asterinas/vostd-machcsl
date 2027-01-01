import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Scratch

/-! A doubleword and four individual bytes are written. The other
four bytes of the Rust representation are padding, left unconstrained. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)

variable {m : Memory} {d : Nat}

open Setup (sp localPA)

def paged (m : Memory) (d : Nat) (pa : PAddr := 0) := put (localPA d 16) 8 pa m
def tagged (m : Memory) (d : Nat) (pa : PAddr := 0) := put (localPA d 8) 1 2 (paged m d pa)
def flagged (m : Memory) (d : Nat) (pa : PAddr := 0) := put (localPA d 9) 1 4 (tagged m d pa)
def both (m : Memory) (d : Nat) (pa : PAddr := 0) (exec : Bool := false) := put (localPA d 10) 1 (PageEntry.perms exec) (flagged m d pa)
def packed (m : Memory) (d : Nat) (pa : PAddr := 0) (exec : Bool := false) := put (localPA d 11) 1 2 (both m d pa exec)

theorem fields (layout : Setup.Layout d) (space : Walk.StackSpace m) (pa : PAddr := 0) (exec : Bool := false) :
    Fields (packed m d pa exec) d pa exec ∧ Writes m (packed m d pa exec) (localPA d 8) 16 := by
  have p := layout.byteOffset 16
  have a := layout.byteOffset 8
  have b := layout.byteOffset 9
  have c := layout.byteOffset 10
  have e := layout.byteOffset 11
  have w := Writes.store m (localPA d 16) 8 pa
  have r := Writes.store (paged m d pa) (localPA d 8) 1 2
  have s := Writes.store (tagged m d pa) (localPA d 9) 1 4
  have t := Writes.store (flagged m d pa) (localPA d 10) 1 (PageEntry.perms exec)
  have u := Writes.store (both m d pa exec) (localPA d 11) 1 2
  have slot := layout.localRoom.slot 16
  have first := Invoke.single layout.localRoom space 8
  have second := Invoke.single layout.localRoom space 9
  have third := Invoke.single layout.localRoom space 10
  have last := Invoke.single layout.localRoom space 11
  have high : Writes (flagged m d pa) (packed m d pa exec) (localPA d 10) 2 :=
    (t.widen (by omega) (by omega)).trans (u.widen (by omega) (by omega))
  have flags : Writes (tagged m d pa) (packed m d pa exec) (localPA d 9) 3 :=
    (s.widen (by omega) (by omega)).trans (high.widen (by omega) (by omega))
  have all : Writes (paged m d pa) (packed m d pa exec) (localPA d 8) 4 :=
    (r.widen (by omega) (by omega)).trans (flags.widen (by omega) (by omega))
  have wp : Word (paged m d pa) (localPA d 16) 8 pa := same (space slot.1.2) _
  have wr : Word (tagged m d pa) (localPA d 8) 1 2 := same (w.has first.space) _
  have ws : Word (flagged m d pa) (localPA d 9) 1 4 := same (r.has (w.has second.space)) _
  have wt : Word (both m d pa exec) (localPA d 10) 1 (PageEntry.perms exec) := same (s.has (r.has (w.has third.space))) _
  have wu : Word (packed m d pa exec) (localPA d 11) 1 2 := same (t.has (s.has (r.has (w.has last.space)))) _
  have tag := flags.keep wr (.inr (by omega))
  have lo := high.keep ws (.inr (by omega))
  have hi := u.keep wt (.inr (by omega))
  have page := all.keep wp (.inl (by omega))
  exact ⟨⟨⟨first.ok,tag⟩,⟨second.ok,lo⟩,⟨third.ok,hi⟩,⟨last.ok,wu⟩,⟨slot.1.1,page⟩⟩,
    (w.widen (by omega) (by omega)).trans (all.widen (by omega) (by omega))⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
