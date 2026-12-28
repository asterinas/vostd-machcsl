import M0.Runtime.Allocation.Spill.Proof

/-! Link the caller at ostdInit+0x8a through the AP table allocation,
memset, every page copy, Once publication and the transition to frameMeta.
All execution uses the existing linked program rows. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

variable {b : BootConfig} {l : Layout b} {m t : Memory} {r : RegMap} {j : Nat}

private theorem finishFields (b : BootConfig) {a : Pools.Arena} {lo hi : PAddr}
    (h : Fields a m lo 0 hi) : Fields a (finalMem b m) lo 0 hi := by
  have w : Shape m (finalMem b m) :=
    ((announcedShape b m).trans (.put _ _ _ _)).trans (.put _ _ _ _)
  refine ⟨w.has h.stack,w.whole h.whole,finalKeep b h.flag ?_ ?_ ?_ ?_,
    finalKeep b h.active ?_ ?_ ?_ ?_,finalKeep b h.base ?_ ?_ ?_ ?_,
    finalKeep b h.limit ?_ ?_ ?_ ?_,finalKeep b h.second ?_ ?_ ?_ ?_,
    finalKeep b h.high ?_ ?_ ?_ ?_,finalKeep b h.cursor ?_ ?_ ?_ ?_,
    finalKeep b h.last ?_ ?_ ?_ ?_⟩
  all_goals decide +kernel

private theorem finishCopies (v : l.Valid) (more : j < b.harts-1) (h : Published l m t j) :
    Published l m (finalMem b t) j := by
  have slotLow := v.plan.slotLow (Nat.le_of_lt more)
  have page := v.page more
  have pageLow := page.low
  rw [v.plan.table_eq] at slotLow pageLow
  exact h.keep page (finalHigh b slotLow h.cell) fun lo _ word =>
    finalHigh b (Nat.le_trans pageLow lo) word

private theorem unchanged (h : Changes m t 16) {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (word : Word m a n x) (s : Stable a n) (hi : apart (alloc+0x38) 8 a n) :
    Word t a n x := by
  obtain ⟨lo,_,ra,lk,cur,_⟩ := s
  by_cases zero : n = 0
  · subst n
    obtain ⟨w,hw⟩ := h.has ⟨_,word⟩
    have eq : w = x := by
      apply BitVec.eq_of_toNat_eq
      have := w.isLt
      have := x.isLt
      omega
    exact eq ▸ hw
  have loc : (alloc + 0x38).toNat = bump.toNat + 8 := by decide +kernel
  refine h.keep word lo ra lk ?_
  unfold apart at cur hi ⊢
  omega

private theorem finish (v : l.Valid) (h : Before l m) {u : Memory} {k : Nat} {q : RegMap}
    (stack : Writes m t framePA 80) (inv : Invariant l t u (b.harts-1))
    (sp : q.get 2 = KernelInit.linked.second) (gp : bootGP q)
    (ha : BitVec.extractLsb' 0 32 (q.get 8) = harts b)
    (trace : program.run b.ram KA.copyBsp ⟨r,m⟩ k = some (resume,⟨q,announced b u⟩)) :
    ∃ out : State, program.run b.ram KA.copyBsp ⟨r,m⟩ (k+5) = some (KA.frameMeta,out) ∧
      AtMeta l m out := by
  have empty := (h.empty.push stack).keep inv.changes
  have cpu := inv.changes.has (stack.has h.id)
  have number := inv.changes.has (stack.has h.count)
  have shape := announcedShape b u
  have full := transfer trace (resumeRun v.plan gp ha (shape.has cpu) (shape.has number))
  obtain ⟨id,count⟩ := finalCPU b cpu number
  refine ⟨_,full,rfl,sp,gp,id,count,finishFields b inv.fields,?_,?_,?_,runShape full,?_,
    t,stack,fun j hj => finishCopies v hj (inv.done j hj)⟩
  · refine other (other ?_ (by decide +kernel) _) (by decide +kernel) _
    rw [announced,ite_eq_left v.multi]
    exact (empty.published b).1
  · refine other (other ?_ (by decide +kernel) _) (by decide +kernel) _
    rw [announced,ite_eq_left v.multi]
    exact (empty.published b).2.1
  · refine other (other ?_ (by decide +kernel) _) (by decide +kernel) _
    rw [announced,ite_eq_left v.multi]
    exact (empty.published b).2.2
  intro a n x word stable upper
  have frame := stable.2.1
  have before := unchanged inv.changes (stack.keep word frame) stable upper
  obtain ⟨_,_,_,_,_,once,ident,ncpu⟩ := stable
  exact finalKeep b before frame once ident ncpu

/-- Common prefix for successful publication and the first rejected
page. The latter case only needs backing for successful copies. -/
theorem through {stop : Nat} (v : l.Valid stop) (args : Args b r) (h : Before l m stop) :
    ∃ (cost : Nat) (q : State) (initial : Memory), stop*538 ≤ cost ∧ cost ≤ stop*541 ∧
      program.run b.ram KA.copyBsp ⟨r,m⟩ (5 + (seedBlocks b + cost)) =
        some (loopNext b stop,q) ∧
      Writes m initial framePA 80 ∧ Stack.Restores r q.mem ∧ LoopRegs b stop q.regs ∧
      bootGP q.regs ∧ Invariant l initial q.mem stop stop := by
  obtain ⟨s,head,a,gp,w,slots⟩ := enter v.plan v.multi args.stack args.count h.stack
  have backing := h.backed.keep w.toShape
  obtain ⟨start,seed,regs,gp',delta,f,src,_⟩ :=
    seedAt v.plan v.multi v.tableMapped v.bank v.tableRequest a (Stack.fields w h.fields)
      (Stack.template w h.template) backing.table
  have init : Invariant l s.mem start.mem 0 stop := by
    rw [← l.lo_zero,← l.hi_zero] at f
    exact ⟨backing.keep delta.toShape,f,src,widen delta,fun _ hj => False.elim (by omega)⟩
  obtain ⟨k,q,lo,hi,run,live,stable,inv⟩ := loop v regs init (Nat.le_refl _)
  exact ⟨k,q,s.mem,lo,hi,transfer head (transfer seed run),w,slots.keep inv.changes,live,
    stable.trans (gp'.trans (gp.trans args.gp)),inv⟩

theorem execute (v : l.Valid) (args : Args b r) (h : Before l m) :
    ∃ (k : Nat) (out : State), blocks b ≤ k ∧ k ≤ blocks b + 3*(b.harts-1) ∧
      program.run b.ram KA.copyBsp ⟨r,m⟩ k = some (KA.frameMeta,out) ∧ AtMeta l m out := by
  obtain ⟨k,q,_,lo,hi,run,w,slots,live,gp,inv⟩ := through v args h
  rw [show loopNext b (b.harts-1) = exitPC from ite_eq_right (Nat.lt_irrefl _)] at run
  have tail := publishCopies v.plan ((h.empty.push w).keep inv.changes) live
    slots args.link
  have path := transfer run tail
  rw [show publish b q.mem = announced b q.mem from (ite_eq_left v.multi).symm] at path
  obtain ⟨out,full,post⟩ := finish (q := doneRegs (calledOnce b r q.regs)) v h w inv rfl
    gp args.saved path
  refine ⟨_,out,?_,?_,full,post⟩
  all_goals rw [blocks,ite_eq_left v.multi]; omega

theorem fromCaller {s : State} (v : l.Valid) (sp : s.regs.get 2 = KernelInit.linked.second)
    (gp : bootGP s.regs) (n : BitVec.extractLsb' 0 32 (s.regs.get 8) = harts b)
    (h : Before l s.mem) :
    ∃ (k : Nat) (out : State), blocks b + 1 ≤ k ∧ k ≤ blocks b + 3*(b.harts-1) + 1 ∧
      program.run b.ram invoke s k = some (KA.frameMeta,out) ∧ AtMeta l s.mem out := by
  obtain ⟨k,out,lo,hi,run,post⟩ := execute v (invokeArgs v.plan sp gp n) h
  exact ⟨k+1,out,by omega,by omega,first (call _ _ _) run,post⟩

open Iris Iris.BI Iris.ProofMode M0.Mapped

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem valid {s : State} (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (bank : b.ram.Within machine.ram) (v : l.Valid)
    (sp : s.regs.get 2 = KernelInit.linked.second) (gp : bootGP s.regs)
    (n : BitVec.extractLsb' 0 32 (s.regs.get 8) = harts b) (h : Before l s.mem) :
    (contract (GF := GF) cpu l s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨_,out,_,_,run,post⟩ := fromCaller v sp gp n h
  have path := program.sound cpu hc bank run
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path
  · iintro H; iexact H
  iintro H
  iexists out
  iframe H
  ipureintro
  exact post

end M0.Runtime.Allocation.Spill
