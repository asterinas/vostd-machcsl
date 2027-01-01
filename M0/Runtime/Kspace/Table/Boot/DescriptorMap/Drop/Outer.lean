import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Pair

/-! The outer release follows one installed pointer. The child
scan either visits the complete 2 MiB run or descends once more to
release the 4 KiB leaf table. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open DirectMap
open Cursor.Dfs.Start (Slice Depth)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u v z : State} {a word parent child : PAddr}
    {r : FreeRAM} {m : Memory} {i d : Nat} {l : Depth} {f : Bytes} {allow : PAddr → Prop}

variable {inv : Cached.Inventory}

def innerPage (b : BootConfig) (inv : Cached.Inventory) (word : PAddr) :=
  if (width b).tag = 1 then Attach.page (Attach.spent inv) (pivot b) else data b word

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem enterSecond (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (lower : width b = .base ∨ width b = .large .second)
    (enter : Release.Enter.Ready b t child cursorDepth (scan b .third))
    (call : Release.Branch.Call b t v child (Attach.fresh inv) cursorDepth (scan b .third) 0)
    (middle : Cursor.Lock.HeldAt b t.mem (Attach.fresh inv) 2)
    (mapped : Memset.Region b.ram (Attach.fresh inv) 4096)
    (last : width b = .base → Cursor.Lock.HeldAt b t.mem (Attach.fresh (Attach.spent inv)) 1)
    (ok : allow (Attach.fresh inv)) (inside : width b = .base → allow (Attach.fresh (Attach.spent inv)))
    (word : PAddr) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(v.own cpu ∗ block (Attach.fresh inv) 4096 (innerPage b inv word))
      Release.Branch.program (jumpPc (v.regs.get 1))
      iprop(u.own cpu ∗ block (Attach.fresh inv) 4096 (innerPage b inv word)) ∧
      Release.Branch.Returned b v u (Attach.fresh inv) (cursorDepth-112) allow := by
  have stop := (outerOnly p small region done lower).2
  have ready := call.enter (l := .second) p enter (by decide +kernel) stop rfl
    (bounded b stop) middle.frame middle.level
  rw [innerRange p small region done lower] at ready
  have safe := call.flag p enter.room middle.frame (flag middle)
  rcases lower with base | large
  · rw [innerPage,ite_eq_left (by rw [base]; rfl)]
    have locked := (last base).keep p call.stack.2.2 enter.room.below
    exact withLeaf (rsw := rsw) (inv := Attach.spent inv) cpu hc image p cov ram small region
      done base ready mapped safe locked (by decide +kernel) ok (inside base)
  rw [innerPage,ite_eq_right (by rw [large]; decide +kernel)]
  exact releaseLeaves (rsw := rsw) cpu hc image p cov ram small region done large ready mapped
    safe ok word

theorem releaseThird (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (h : Post b s t child)
    (held : Cursor.Lock.HeldAt b s.mem child (livePage b).level)
    (mapped : Memset.Region b.ram child 4096) (root : livePage b = .large .third)
    (lower : width b = .base ∨ width b = .large .second)
    (middle : Cursor.Lock.HeldAt b s.mem (Attach.fresh inv) 2)
    (nextRegion : Memset.Region b.ram (Attach.fresh inv) 4096)
    (last : width b = .base → Cursor.Lock.HeldAt b s.mem (Attach.fresh (Attach.spent inv)) 1)
    (ok : allow child) (below : allow (Attach.fresh inv))
    (inside : width b = .base → allow (Attach.fresh (Attach.spent inv)))
    (word : PAddr) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop((t.own cpu ∗ block child 4096 (Attach.page inv (vpn b))) ∗
        block (Attach.fresh inv) 4096 (innerPage b inv word)) Release.Branch.program returnPC
      iprop((u.own cpu ∗ block child 4096 (Attach.page inv (vpn b))) ∗
        block (Attach.fresh inv) 4096 (innerPage b inv word)) ∧
      Release.Branch.Returned b t u child cursorDepth allow := by
  obtain ⟨start,stop⟩ := outerOnly p small region done lower
  have enter := ready h p small held root
  have idx : vpn b = 0 := by
    rw [vpn,root,← first p small (by intro e; cases e)]
    exact start
  have recur := fun v call => enterSecond (rsw := rsw) (inv := inv) cpu hc image p cov ram small
    region done lower enter (v := v) call (afterDrop h p middle) nextRegion
    (fun leaf => afterDrop h p (last leaf)) below inside word
  obtain ⟨u,path,out⟩ := Release.Branch.descend (rsw := rsw) cpu hc image p cov ram
    (block (Attach.fresh inv) 4096 (innerPage b inv word)) ok enter mapped
    (flag (afterDrop h p held)) stop (pointer inv 0) (fitsFrame middle.frame small)
    (fun _ _ _ => False.elim (by omega)) recur
  rw [idx]
  rw [releasedAt h] at path
  exact ⟨u,path,out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
