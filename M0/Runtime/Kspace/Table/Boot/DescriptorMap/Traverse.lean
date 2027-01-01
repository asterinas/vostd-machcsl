import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Range
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Probe
import M0.Runtime.Kspace.Table.Cursor.Lock.Held
import M0.Runtime.Kspace.Table.Cursor.Dfs.Clear.Link

/-! For an interval that stops at level three, inspect every selected
entry in the borrowed table and return with the parent lock held. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

def scanRows := Cursor.Lock.rows ++ Cursor.Dfs.Clear.rows

structure Scanned (b : BootConfig) (s v : State) (child : PAddr) (y : BitVec 32) : Prop where
  ready : Cursor.Lock.ReadyAt b s child b.limit y cursorDepth
    DirectMap.Next.location (descriptorStart b) (descriptorEnd b)
  trace : ∃ t, Cursor.Lock.PostAt b s t child b.limit y cursorDepth
      DirectMap.Next.location (descriptorStart b) (descriptorEnd b) (slice b).base ∧
    Cursor.Dfs.Restored t v (cursorDepth-240) ∧
    Writes t.mem v.mem (physical (Cursor.Dfs.Start.sp (cursorDepth-240))) 128

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem scan (small : Cursor.wide b.limit = false)
    (h : Cursor.Lock.ReadyAt b s child b.limit y cursorDepth
      DirectMap.Next.location (descriptorStart b) (descriptorEnd b))
    (region : Memset.Region b.ram child 4096) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Lock.entry
      iprop(s.own cpu ∗ block child 4096 (fun _ => 0)) scanRows Cursor.Lock.returnPC
      iprop(v.own cpu ∗ block child 4096 (fun _ => 0)) ∧ Scanned b s v child y := by
  obtain ⟨t,path,post⟩ := Cursor.Lock.runAt (rsw := rsw) cpu hc image p cov ram h (aligned p small)
  have ready := Cursor.Dfs.fromLockAt (r := slice b) p h post (valid p small) (level small)
    (by decide +kernel)
  obtain ⟨v,loop,done⟩ := Cursor.Dfs.Clear.run (rsw := rsw) cpu hc image p cov ram
    (Cursor.Dfs.Clear.ofRange ready) region
  have ret : Cursor.Dfs.Empty.exitPC t = Cursor.Lock.returnPC := by
    rw [Cursor.Dfs.Empty.exitPC,post.ra]
    decide +kernel
  rw [ret] at loop
  exact ⟨v,(path.frame _).append loop,h,t,post,done.restored,done.writes⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
