import M0.Runtime.Allocation.Final
import M0.Runtime.Transport.Frame

/-! A uniform execution theorem from copy_bsp_for_ap to the entry of
FrameMeta. The one-hart path restores the stack and skips the allocator.
The multi-hart path executes all allocation, copy, and publication blocks.
No premise predicts an execution result or a block trace. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early

set_option maxHeartbeats 2300000
set_option maxRecDepth 16384

structure Args (b : BootConfig) (r : RegMap) : Prop where
  link : r.get 1 = resume
  stack : r.get 2 = KernelInit.linked.second
  gp : bootGP r
  saved : BitVec.extractLsb' 0 32 (r.get 8) = harts b
  count : (r.get 10).toNat = b.harts

structure Before (b : BootConfig) (m : Memory) : Prop where
  stack : Stack m
  fields : Fields b m (table b)
  empty : Empty m
  id : Has m current 4
  count : Has m num 4
  copies : 1 < b.harts → Template m ∧ Backing b m ∧ TableSpace b m

def blocks (b : BootConfig) :=
  if 1 < b.harts then 5 + ((seedBlocks b + (b.harts-1)*538) + (7 + 5)) else 7

def Stable (a : PAddr) (n : Nat) :=
  a.toNat + n ≤ Input.Tail.apPA.toNat ∧ apart framePA 80 a n ∧ apart savedPC 8 a n ∧
  apart Report.alloc 4 a n ∧ apart bump 8 a n ∧ apart Report.storages 20 a n ∧
  apart current 4 a n ∧ apart num 4 a n

instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

structure AtMeta (b : BootConfig) (m : Memory) (s : State) : Prop where
  link : s.regs.get 1 = (rv_pc% KA.ostdInit [69])
  stack : s.regs.get 2 = KernelInit.linked.second
  gp : bootGP s.regs
  id : Report.Word s.mem current 4 0
  count : Report.Word s.mem num 4 (harts b)
  allocator : Report.Allocator b s.mem
  copies : Report.Copies b s.mem
  shape : s.mem.map View.area = m.map View.area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word s.mem a n v
  pages : ∃ start, Writes m start framePA 80 ∧
    ∀ i < b.harts-1, Snapshot b start s.mem i

variable {b : BootConfig} {r : RegMap} {m t u : Memory}

theorem runShape {s t : State} {bank : RamBank} {pc pf : PAddr} {n : Nat}
    (run : program.run bank pc s n = some (pf,t)) :
    t.mem.map View.area = s.mem.map View.area := by
  let sim : Simulation := {
    rel := fun old new => old = new ∧ old.map View.area = s.mem.map View.area
    access := by
      rintro old after new a n v w ⟨rfl,h⟩ exec
      exact ⟨after,exec,rfl,(View.shape exec).trans h⟩
  }
  obtain ⟨_,_,_,_,shape⟩ := sim.run (t := s) ⟨rfl,rfl,rfl⟩ run
  exact shape

private theorem result (p : Plan b) (bound : metaStart b ≤ linearLimit) (h : Before b m)
    (w : Writes m t framePA 80) (hist : History b t u (b.harts-1))
    (alloc : Report.Allocator b u) (copies : ∀ i : Fin (b.harts-1), Report.Copy b u i)
    (s : RegMap) (sp : s.get 2 = KernelInit.linked.second) (gp : bootGP s)
    (ha : BitVec.extractLsb' 0 32 (s.get 8) = harts b)
    (head : program.run b.ram KA.copyBsp ⟨r,m⟩ (blocks b - 5) = some (resume,⟨s,announced b u⟩)) :
    ∃ out : State, program.run b.ram KA.copyBsp ⟨r,m⟩ (blocks b) = some (KA.frameMeta,out) ∧
      AtMeta b m out := by
  have cpu := hist.has (w.has h.id)
  have num := hist.has (w.has h.count)
  have done := announcedShape b u
  have trace := transfer head (resumeRun p gp ha (done.has cpu) (done.has num))
  rw [Nat.sub_add_cancel (show 5 ≤ blocks b by unfold blocks; split <;> omega)] at trace
  obtain ⟨id,count⟩ := finalCPU b cpu num
  have empty := (h.empty.push w).keep hist.toChanges
  refine ⟨_,trace, rfl,sp,gp,id,count, finalAllocator alloc, finalCopies p bound empty copies,
    runShape trace,?_,t,w, fun i hi => finalSnapshot p bound hi (hist.pages i hi)⟩
  rintro a n v word ⟨lo,frame,ra,lock,cur,once,ident,ncpu⟩
  exact finalKeep b (hist.keep (w.keep word frame) lo ra lock cur) frame once ident ncpu

theorem toMeta (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (args : Args b r) (h : Before b m) :
    ∃ out : State, program.run b.ram KA.copyBsp ⟨r,m⟩ (blocks b) = some (KA.frameMeta,out) ∧
      AtMeta b m out := by
  by_cases multi : 1 < b.harts
  · obtain ⟨src,backing,table⟩ := h.copies multi
    obtain ⟨s,head,a,gp,w,slots⟩ := enter p multi args.stack args.count h.stack
    obtain ⟨q,run,regs,gp',alloc,pages,hist⟩ := throughCopies p multi bound a
      (Stack.fields w h.fields) (Stack.template w src) (backing.keep w.toShape)
      (fun i hi => w.has (table i hi))
    have tail := publishCopies p ((h.empty.push w).keep hist.toChanges) regs
      (slots.keep hist.toChanges) args.link
    refine result p bound h w hist alloc pages (doneRegs (calledOnce b r q.regs)) rfl
      (gp'.trans (gp.trans args.gp)) args.saved ?_
    rw [announced, ite_eq_left multi, blocks, ite_eq_left multi]
    rw [show 5 + ((seedBlocks b + (b.harts-1)*538) + (7+5)) - 5 =
      5 + ((seedBlocks b + (b.harts-1)*538) + 7) by omega]
    exact transfer head (transfer run tail)
  have one : b.harts = 1 := by have := p.valid.hartsPos; omega
  obtain ⟨t,head,w,slots⟩ := count p args.stack args.count h.stack
  rw [show requestPC b = skipPC from ite_eq_left one] at head
  have tail := Stack.single p (r := counted b r) rfl args.link slots
  have zero : b.harts-1 = 0 := by omega
  have ht : table b = dst b (b.harts-1) := by
    rw [zero]
    exact congrArg Allocator.Cursor.tail (p.skipCursor one)
  have fields := Stack.fields w h.fields
  rw [ht] at fields
  have hist : History b t t (b.harts-1) := ⟨.refl _,fun _ hi => False.elim (by omega)⟩
  refine result p bound h w hist fields.report (fun i => False.elim (by have := i.isLt; omega))
    (Stack.pop r (counted b r)) rfl args.gp args.saved ?_
  rw [announced,ite_eq_right multi,blocks,ite_eq_right multi]
  exact first head (first (k := 0) tail rfl)

variable [platform : Board] [BootWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
  [MachGS hlc GF] [CurCtx]

theorem toMetaPath (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (bank : b.ram.Within machine.ram) (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (args : Args b r) (h : Before b m) :
    ∃ out : State, Mapped.path (GF := GF) cpu c KA.copyBsp (State.own cpu ⟨r,m⟩)
      program.rows KA.frameMeta (out.own cpu) ∧ AtMeta b m out := by
  obtain ⟨t,run,post⟩ := toMeta p bound args h
  exact ⟨t,program.sound cpu hc bank run,post⟩

end M0.Runtime.Allocation
