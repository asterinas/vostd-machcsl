import M0.Runtime.Metadata.Join
import M0.DeviceTree.Iterator.End
import M0.Runtime.Allocation.CountNode

/-! Connect the linked child-iterator exit to count_processors and
the arguments to the AP setup call in ostd::init. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Iterator
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Allocation (Plan head_word cons_word read_ext)
open M0.Runtime.Allocation.Processors
open M0.Runtime.Node.Property (Slice Reader)
open M0.Runtime.Node.Cpus (memory)
open M0.Runtime.Report

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {r t : RegMap} {st s : Bytes} {m : Memory}
  {pa : PAddr} {dt : File} {j : Nat}

theorem countLayout : Layout 0x3d20 0x3e00 0x3db0 := by
  constructor <;> decide +kernel

theorem countCall (live : Live r b.harts) (ra : r.get 1 = backPC)
    (dst : r.get 10 = sp+0xe0) (ptr : r.get 11 = Buffer.dst) :
    Call r 0x3d20 0x3e00 0x3db0 := by
  refine ⟨live.stack.trans ?_,dst.trans ?_,ptr.trans ?_,?_⟩
  all_goals try rw [ra]
  all_goals decide +kernel

theorem endLive (h : Live r b.harts) (abi : Node.Property.Returned r t) :
    Live t b.harts :=
  ⟨abi.sp.trans h.stack,abi.gp.trans h.gp,
    (congrArg (BitVec.extractLsb' 0 32) abi.s0).trans h.count,
    abi.s1.trans h.cpu,abi.s2.trans h.type,
    (abi.saved 21 (by decide) (by decide)).trans h.fromPtr,
    (abi.saved 22 (by decide) (by decide)).trans h.toPtr,
    (abi.saved 23 (by decide) (by decide)).trans h.threshold,
    (abi.saved 24 (by decide) (by decide)).trans h.marker,
    (abi.saved 25 (by decide) (by decide)).trans h.three⟩

theorem endHeld (h : Held b (memory st m)) (kept : Kept st s 0x3d20 0x3e00 0x3db0) :
    Held b (memory s m) := by
  apply h.keep (t := memory s m) rfl
  intro a n v w ha
  let src : Span := ⟨initStackPA,initStackSize,st⟩
  let dst : Span := ⟨initStackPA,initStackSize,s⟩
  by_cases hit : src.covers a n = true
  · rw [memory,head_word (s := dst) hit]
    have eq := (head_word (s := src) hit).mp w
    refine Eq.trans ?_ eq
    apply read_ext
    intro k _
    have region : initStackPA.toNat + 0x3e08 ≤ base.toNat := by decide +kernel
    have gap : 0x3e08 ≤ src.offset a + k := by
      change 0x3e08 ≤ a.toNat - initStackPA.toNat + k
      omega
    exact kept (src.offset a + k) (by omega) (by omega) (by omega)
  rw [memory,cons_word (s := dst) hit]
  exact (cons_word (s := src) hit).mp w

theorem countBack (p : Plan b allowHigh) (live : Live r b.harts) (held : Held b (memory st m))
    (empty : Early.read st 0x3e00 8 = 0) :
    ∃ t, program.run b.ram backPC (Stack.frame r st m) 3 =
      some (Allocation.invoke,t) ∧ Metadata.Arguments b t ∧ t.mem = memory st m := by
  have zero : Word (memory st m) childPA 8 0 := by
    have hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers childPA 8 = true :=
      by decide +kernel
    have loc : childPA.toNat - initStackPA.toNat = 0x3e00 := by decide +kernel
    rw [memory,head_word (s := Span.mk initStackPA initStackSize st) hit]
    simp only [Span.read,Span.offset,loc,empty]
  obtain ⟨step,live'⟩ := nextChild p live zero
  obtain ⟨old,slots⟩ := held.slots
  have exit := Allocation.Processors.endCount p live'.stack slots live'.count
  exact ⟨_,Allocation.first step exit,⟨rfl,live'.gp,live'.count,
    held.contents,held.fixed,held.regions⟩,rfl⟩

theorem endBlocks (p : Plan b allowHigh) (reader : Reader b.ram m pa dt)
    (live : Live r b.harts) (held : Held b (memory st m)) (ra : r.get 1 = backPC)
    (dst : r.get 10 = sp+0xe0) (ptr : r.get 11 = Buffer.dst)
    (slice : Slice st 0x3db0 pa dt j) (active : st 0x3df8 = 0)
    (room : j+4 ≤ Fdt.word dt 36) (stop : Stop dt j) :
    ∃ t, program.run b.ram KA.fdtChild (Stack.frame r st m) 18 =
      some (Allocation.invoke,t) ∧ Metadata.Arguments b t ∧ ∃ xs, t.mem = memory xs m := by
  obtain ⟨t,s,run,post⟩ := endRun (Node.Cpus.context p).window reader countLayout
    (countCall live ra dst ptr) slice active room stop
  rw [ra] at run
  obtain ⟨u,rest,args,mem⟩ := countBack p (endLive live post.abi) (endHeld held post.kept) post.empty
  exact ⟨u,Program.chain run rest,args,s,mem⟩

theorem endCount (p : Plan b allowHigh) (reader : Reader b.ram m pa dt)
    (live : Live r b.harts) (held : Held b (memory st m)) (ra : r.get 1 = backPC)
    (dst : r.get 10 = sp+0xe0) (ptr : r.get 11 = Buffer.dst)
    (slice : Slice st 0x3db0 pa dt j) (active : st 0x3df8 = 0)
    (room : j+4 ≤ Fdt.word dt 36) (stop : Stop dt j) :
    ∃ k t, program.run b.ram KA.fdtChild (Stack.frame r st m) k =
      some (Allocation.invoke,t) ∧ Metadata.Arguments b t ∧ ∃ xs, t.mem = memory xs m :=
  ⟨18,endBlocks p reader live held ra dst ptr slice active room stop⟩

theorem endNext (p : Plan b allowHigh) (reader : Reader b.ram m pa dt) (h : AtNext b b.harts m r s st)
    (slice : Slice st 0x3db0 pa dt j) (active : st 0x3df8 = 0)
    (room : j+4 ≤ Fdt.word dt 36) (stop : Stop dt j) :
    ∃ k t, program.run b.ram KA.fdtChild (Stack.frame r s m) k =
      some (Allocation.invoke,t) ∧ Metadata.Arguments b t := by
    obtain ⟨k,t,run,args,_⟩ := endCount p reader h.live h.held.toHeld h.ra h.dst h.ptr
      (h.kept.slice slice) (h.kept.flag.trans active) room stop
    exact ⟨k,t,run,args⟩

end M0.Runtime.Iterator
