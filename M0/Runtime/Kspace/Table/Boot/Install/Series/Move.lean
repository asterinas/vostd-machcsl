import M0.Runtime.Kspace.Table.Boot.Install.Series.After
import M0.Runtime.Kspace.Table.Boot.Linear.TailMove

/-! Return from the insertion, move forward and test the new extent.
All three operations use the state returned by the preceding call. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap Linear Linear.Fill
open Install.Leaf (cursorBase)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

variable {q : Request}

variable {src : State}

theorem Valid.selected (ok : Valid q) (more : i < q.steps) :
    largest (q.target i) (q.address i) (q.bytes i) = q.page := ok.span.selected more

theorem forward (ok : Valid q) (more : i < q.steps) (back : Back b q src s v z i) :
    Forward.Advance.Ready z cursorBase (Stack.addr cursorDepth) (q.address i) q.page q.lock := by
  refine ⟨back.ready,ok.bound,?_⟩
  intro crosses
  obtain ⟨guard,inside⟩ := ok.edge i more crosses
  obtain ⟨lo,hi,_⟩ := guardBounds q.page
  refine ⟨back.ready,guard,crosses.2,inside,?_,?_,?_,by decide +kernel,by decide +kernel⟩
  · rw [guardAddr]
    exact back.guard.active
  · rw [guardAddr]
    exact Nat.le_trans (by decide +kernel) lo
  rw [guardAddr]
  exact hi

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K) (p : Plan b)
include hc image access

theorem advance (ok : Valid q) (more : i < q.steps) (back : Back b q src s v z i)
    (call : Largest.Next.PostAt q.mapper t src cursorDepth (q.target i) (q.address i) (q.bytes i)) :
    ∃ w, Binary.path phys K cpu cfg KA.moveForward (z.own cpu)
      Forward.Boundary.rows (Mapper.returnPC q.mapper) (w.own cpu) ∧
      Move q z w i ∧
      (∀ k ∈ DirectMap.Enter.slots.map Prod.fst, w.regs.get k = src.regs.get k) ∧
      Walk.StackSpace w.mem ∧ w.regs.get 2 = Stack.addr cursorDepth := by
  obtain ⟨w,path,out⟩ := Forward.Advance.run cpu hc image access (forward ok more back)
  obtain ⟨_,_,sent,_⟩ := call.trace
  obtain ⟨_,tail⟩ := back.tail
  rw [tail.ra,sent.ra,show jumpPc (Mapper.returnPC q.mapper) =
    Mapper.returnPC q.mapper by unfold Request.mapper; cases q.exec <;> decide +kernel] at path
  obtain ⟨stack,ra,_,kept,space⟩ := out.fields
  exact ⟨w,path,out,restoredSlots (src := src) (z := w) tail ra kept,space back.space,stack⟩

include p in
theorem finish (ok : Valid q) (more : i < q.steps) (pre : Prepared b q s i)
    (out : Written b q s v i) :
    ∃ u, Binary.path phys K cpu cfg PTE.Write.exitPC (v.own cpu) (finishRowsAt q.mapper) (q.pc (i+1))
      (u.own cpu) ∧ Result b q s u (i+1) := by
  obtain ⟨src,t,call,saved⟩ := pre.saved
  obtain ⟨_,_,sent,_⟩ := call.trace
  obtain ⟨z,ret,back⟩ := Leaf.restore (src := src) (g := q.lock) cpu hc image access p
    pre.ready saved sent.stack pre.current out
  obtain ⟨w,path,moved,kept,space,stack⟩ := advance cpu hc image access ok more back call
  obtain ⟨u,loop,iter⟩ := Largest.Next.resumeAt (z := w) cpu hc image access call
    (ok.span.rangeAt (Nat.le_of_lt more)) (ok.span.positive more) kept space stack
  have pa : q.target i + q.page.word = q.target (i+1) := (succ q.page q.pa i).1.symm
  have va : q.address i + q.page.word = q.address (i+1) := (succ q.page q.va i).1.symm
  have n : q.bytes i - q.page.word = q.bytes (i+1) := (succ q.page q.amount i).2.symm
  rw [ok.selected more,pa,va,n] at iter
  rw [ok.selected more,n] at loop
  refine ⟨u,(ret.append path).append loop,result p ok more pre out back moved iter ?_⟩
  intro r other
  have slot : ((8,144) : BitVec 5 × BitVec 12) ∈ DirectMap.Enter.slots := by decide +kernel
  have eq := (saved _ slot).2.symm.trans (other _ slot).2
  exact iter.root.trans ((kept 8 (by decide +kernel)).trans (congrArg Prod.fst (Option.some.inj eq)))

end M0.Runtime.Kspace.Table.Boot.Install.Series
