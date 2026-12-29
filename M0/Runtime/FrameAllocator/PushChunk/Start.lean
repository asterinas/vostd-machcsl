import M0.Runtime.FrameAllocator.Insert.Link
import M0.Runtime.FrameAllocator.Enlist.Link

/-! Save the caller, check the power-of-two constraint and claim an
unused descriptor. The chunk has exclusive metadata at this boundary.
It will only be visible to the buddy list after the probe. -/
namespace M0.Runtime.FrameAllocator.PushChunk
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def startRows := Insert.rows ++ Enlist.rows

theorem startSize : startRows.length = 59 ∧ (startRows.map Prod.fst).Nodup := by decide +kernel

structure Start (b : BootConfig) (s t : State) (lo : PAddr) (k : Nat) : Prop where
  trace : ∃ u, Insert.Post s u lo k ∧ Enlist.Post b u t lo k

variable {b : BootConfig} {s t : State} {lo : PAddr} {k : Nat}

theorem Start.owned (out : Start b s t lo k) : Enlist.Owned b t.mem lo k := by
  obtain ⟨_,_,step⟩ := out.trace
  exact step.owned

theorem Start.keep {a n x} (out : Start b s t lo k) (p : Plan b) (f : Slot.Frame b lo)
    (old : Word s.mem a n x)
    (save : apart (physical (Insert.sp+88)) 104 a n := by decide +kernel)
    (scratch : apart (physical Insert.dst) 16 a n := by decide +kernel)
    (below : a.toNat + n ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Word t.mem a n x := by
  obtain ⟨_,enter,step⟩ := out.trace
  exact step.keep p f (enter.keep old save scratch) below

theorem start [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Insert.Ready s lo k) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b lo) (cell : Slot.Cell b s.mem lo) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Insert.entry (s.own cpu)
      startRows Enlist.exitPC (t.own cpu) ∧ Start b s t lo k := by
  obtain ⟨u,enter,first⟩ := Insert.path cpu hc bank (Tree.access cpu hc b rsw) h pub f
  have ready := Enlist.ready p first f cell
  have claim := Enlist.path (rsw := rsw) cpu hc bank p cov ram ready
  exact ⟨_,enter.append claim,⟨_,first,Enlist.post p ready⟩⟩

end M0.Runtime.FrameAllocator.PushChunk
