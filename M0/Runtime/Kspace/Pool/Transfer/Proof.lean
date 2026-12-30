import M0.Runtime.Kspace.Pool.Transfer.Next

/-! Repeated out-of-range transfer calls. At each boundary the
previous allocation frame has already been restored, the order
decreases by one and the stack pointer decreases by 64 bytes.
Only stack words can have changed. -/
namespace M0.Runtime.Kspace.Pool.Transfer
open MachCSL M0.Early Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {s : State} {src dst sp : PAddr} {k n : Nat}

def trace (n : Nat) := (List.replicate n descentSites).flatten

theorem trace_size (n : Nat) : (trace n).length = 60*n := by
  have size : descentSites.length = 60 := by
    simpa only [descentRows,code,List.length_map] using descentSize.1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace,List.replicate_succ,List.flatten_cons,List.length_append,size]
    rw [trace] at ih
    omega

theorem down_zero (sp : PAddr) : down sp 0 = sp := BitVec.add_zero _

theorem down_succ (sp : PAddr) (n : Nat) : down sp (n+1) = down (frame sp) n := by
  unfold down frame
  rw [Nat.mul_succ,Nat.add_comm (64*n),BitVec.ofNat_add,BitVec.neg_add,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem step (args : Args s src dst sp k) (space : Walk.StackSpace s.mem)
    (l : Layout sp) (high : 32 ≤ k) (fits : k < 2^64) :
    ∃ t, Early.run entry s descentSites imageBank = some (entry,t) ∧
      Descended s t src dst sp k 1 := by
  obtain ⟨u,begin,call⟩ := start args space l.toSlots
  have ra : jumpPc (u.regs.get 1) = testPC := by rw [call.ra]; decide +kernel
  have room : Walk.StackSpace u.mem := fun hit => call.writes.has (space hit)
  obtain ⟨v,alloc,back⟩ := reject call.stack call.order ra room l.global high fits
  obtain ⟨t,branch,sub⟩ := nextRun back.tag ((back.regs 2 (by decide)).trans call.stack)
    ((back.regs 9 (by decide)).trans call.requested) ((back.regs 19 (by decide)).trans call.source)
    ((back.regs 8 (by decide)).trans call.destination) (by omega) fits
  have low := l.low
  have middle := l.below
  have top := l.high
  refine ⟨t,run_chain (run_chain begin alloc) branch,sub.toArgs,
    sub.gp.trans (back.gp.trans call.gp),fun _ => sub.ra,?_⟩
  rw [sub.mem]
  exact (call.writes.widen (by omega) top).trans (back.writes.widen low (by omega))

theorem repeatSteps (args : Args s src dst sp k) (space : Walk.StackSpace s.mem)
    (layouts : ∀ j < n, Layout (down sp j)) (high : n + 31 ≤ k) (fits : k < 2^64) :
    ∃ t, Early.run entry s (trace n) imageBank = some (entry,t) ∧
      Descended s t src dst sp k n := by
  induction n generalizing s sp k with
  | zero =>
    refine ⟨s,rfl,?_,rfl,fun h => False.elim (by omega),.refl _ _ _⟩
    rw [down_zero,Nat.sub_zero]; exact args
  | succ n ih =>
    have current := layouts 0 (Nat.succ_pos _)
    rw [down_zero] at current
    obtain ⟨u,first,post⟩ := step args space current (by omega) fits
    have later : ∀ j < n, Layout (down (frame sp) j) := by
      intro j hj
      rw [← down_succ]
      exact layouts _ (Nat.succ_lt_succ hj)
    have room : Walk.StackSpace u.mem := fun hit => post.writes.has (space hit)
    have child : Args u src dst (frame sp) (k-1) := post.toArgs
    obtain ⟨t,rest,result⟩ := ih child room later (by omega) (by omega)
    rw [trace,List.replicate_succ,List.flatten_cons]
    refine ⟨t,run_chain first rest,?_,result.gp.trans post.gp,?_,post.writes.trans result.writes⟩
    · rw [down_succ,show k-(n+1) = k-1-n by omega]
      exact result.toArgs
    intro _
    cases n with
    | zero =>
      have eq : t = u := (congrArg Prod.snd (Option.some.inj rest)).symm
      rw [eq]; exact post.ra (by decide)
    | succ n => exact result.ra (Nat.succ_pos _)

theorem descend (args : Args s src dst sp k) (space : Walk.StackSpace s.mem)
    (layouts : ∀ j < n, Layout (down sp j)) (high : n + 31 ≤ k) (fits : k < 2^64) :
    ∃ t, Route descentSites entry s entry t ∧ Descended s t src dst sp k n := by
  obtain ⟨t,path,done⟩ := repeatSteps args space layouts high fits
  refine ⟨t,⟨trace n,?_,path⟩,done⟩
  intro i hi
  obtain ⟨_,mem,inside⟩ := List.mem_flatten.mp hi
  rw [(List.mem_replicate.mp mem).2] at inside
  exact inside

end M0.Runtime.Kspace.Pool.Transfer
