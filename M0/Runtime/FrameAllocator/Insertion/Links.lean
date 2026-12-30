import M0.Runtime.FrameAllocator.Insertion.Push
import M0.Runtime.FrameAllocator.Enlist.Read

/-! Dynamic writes of the ID and both pending links use the same
descriptor translation for the local and global buddy sets. -/
namespace M0.Runtime.FrameAllocator.Insertion
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris

set_option maxHeartbeats 1400000
set_option maxRecDepth 65536

variable {b : BootConfig} {u : State} {lo id target p : PAddr}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)

def withTag (b : BootConfig) (lo id : PAddr) (m : Memory) := put (Slot.pa b lo 7) 8 id m

def links (b : BootConfig) (lo : PAddr) (m : Memory) (target : PAddr) :=
  put (Slot.pa b lo 1) 8 0 (put (Slot.pa b lo 0) 8 target m)

include hc access

theorem tagAt {tag : Row} {tailPC : PAddr}
    (dyn : Claim.Dynamic cpu cfg K (Slot.va lo 7) (Slot.pa b lo 7))
    (cursor : u.regs.get 9 = Unused.cursor lo) (value : u.regs.get 12 = id)
    (slot : Has u.mem (Slot.pa b lo 7) 8)
    (decoded : tag.op.ast = .STORE (56,.Regidx 12,.Regidx 9,8))
    (loc : CodeRange p 4) (npc : tag.npc p = tailPC) :
    Binary.path phys K cpu cfg p (u.own cpu) [(p,tag)] tailPC
      ((⟨u.regs,withTag b lo id u.mem⟩ : State).own cpu) := by
  rw [← npc]
  exact Fill.store cpu hc access (s := u) dyn p tag 9 12 56 id
    (by rw [cursor]; rfl) value slot decoded loc

theorem linkAt {first second : Row}
    (dyn : ∀ i, i < 8 → Claim.Dynamic cpu cfg K (Slot.va lo i) (Slot.pa b lo i))
    (cursor : u.regs.get 9 = Unused.cursor lo) (head : u.regs.get 11 = target)
    (prev : u.regs.get 12 = 0) (a : Has u.mem (Slot.pa b lo 0) 8)
    (z : Has u.mem (Slot.pa b lo 1) 8)
    (opA : first.op.ast = .STORE (0,.Regidx 11,.Regidx 9,8))
    (opB : second.op.ast = .STORE (8,.Regidx 12,.Regidx 9,8))
    (locA : CodeRange p 4) (locB : CodeRange (p+2) 4)
    (npcA : first.npc p = p+2) (npcB : second.npc (p+2) = p+4) :
    Binary.path phys K cpu cfg p (u.own cpu) [(p,first),(p+2,second)] (p+4)
      ((⟨u.regs,links b lo u.mem target⟩ : State).own cpu) := by
  let v : State := ⟨u.regs,put (Slot.pa b lo 0) 8 target u.mem⟩
  have storeA := Fill.store cpu hc access (s := u) (dyn 0 (by decide)) p first 9 11 0 target
    (by rw [cursor]; rfl) head a opA locA
  have storeB := Fill.store cpu hc access (s := v) (dyn 1 (by decide)) (p+2) second 9 12 8 0
    (by exact congrArg (· + 8) cursor) prev (z.put _ _ _) opB locB
  rw [npcA] at storeA
  rw [npcB] at storeB
  exact storeA.append storeB

end M0.Runtime.FrameAllocator.Insertion
