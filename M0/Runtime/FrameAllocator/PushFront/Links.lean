import M0.Code.Advance
import M0.Runtime.FrameAllocator.PushFront.Publish

/-! Store the forward and backward links through the descriptor mapping. The
descriptor's physical address is independent of the image bank. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat} {id total : PAddr}

def links (b : BootConfig) (lo : PAddr) (m : Memory) (target : PAddr := 0) :=
  put (Slot.pa b lo 1) 8 0 (put (Slot.pa b lo 0) 8 target m)

def linked (b : BootConfig) (lo : PAddr) (k : Nat) (id : PAddr) (t : State) : State :=
  let u := published b lo k id t
  ⟨u.regs,links b lo u.mem⟩

theorem linksEdit (l : Layout b lo k) (m : Memory) (target : PAddr := 0) :
    Writes m (links b lo m target) (Slot.pa b lo 0) 16 := by
  have pos := l.position 1
  exact ((Writes.store m (Slot.pa b lo 0) 8 target).widen (Nat.le_refl _) (by omega)).trans
    ((Writes.store _ (Slot.pa b lo 1) 8 0).widen (by omega) (by omega))

theorem publishEdit (l : Layout b lo k) (m : Memory) (id : PAddr) :
    Writes (withTag b lo id m) (withTail b lo k id m) (slot k) 16 := by
  have a : (field k 0).toNat = (slot k).toNat := by
    rw [l.location 0]; rfl
  have z : (field k 8).toNat = (slot k).toNat + 8 := l.location 8
  exact ((Writes.store _ (field k 0) 8 (Unused.cursor lo)).widen (by omega) (by omega)).trans
    ((Writes.store _ (field k 8) 8 (Unused.cursor lo)).widen (by omega) (by omega))

theorem postPublish (l : Layout b lo k) (m : Memory) (id : PAddr) :
    Shape m (withTail b lo k id m) :=
  (Shape.put _ _ _ _).trans (publishEdit l m id).toShape

theorem linkAt {u : State} {target : PAddr} [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ i, i < 8 → Claim.Dynamic cpu cfg K (Slot.va lo i) (Slot.pa b lo i))
    (cursor : u.regs.get 9 = Unused.cursor lo) (head : u.regs.get 11 = target)
    (prev : u.regs.get 12 = 0) (a : Has u.mem (Slot.pa b lo 0) 8)
    (z : Has u.mem (Slot.pa b lo 1) 8) :
    Binary.path phys K cpu cfg linksPC (u.own cpu) linkRows countPC
      ((⟨u.regs,links b lo u.mem target⟩ : State).own cpu) := by
  let v : State := ⟨u.regs,put (Slot.pa b lo 0) 8 target u.mem⟩
  have first := Fill.store cpu hc access (s := u) (dyn 0 (by decide)) linksPC nextRow 9 11 0 target
    (by rw [cursor]; rfl) head a
  have second := Fill.store cpu hc access (s := v) (dyn 1 (by decide)) (rv_next% linksPC [1]) prevRow 9 12 8 0
    (by exact congrArg (· + 8) cursor) prev (z.put _ _ _)
  exact first.append second

theorem linkPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ i, i < 8 → Claim.Dynamic cpu cfg K (Slot.va lo i) (Slot.pa b lo i))
    (l : Layout b lo k) (h : Tagged b r s t lo k id total) :
    Binary.path phys K cpu cfg linksPC ((published b lo k id t).own cpu) linkRows countPC
      ((linked b lo k id t).own cpu) := by
  have edit := postPublish l t.mem id
  exact linkAt (u := published b lo k id t) cpu hc access dyn h.ready.cursor h.nil rfl
    (edit.has ⟨_,h.ready.owned.first⟩) (edit.has ⟨_,h.ready.owned.second⟩)

end M0.Runtime.FrameAllocator.PushFront
