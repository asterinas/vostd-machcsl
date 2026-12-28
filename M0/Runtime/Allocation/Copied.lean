import M0.Runtime.Allocation.CountNode

/-! Refine the ten-word copy theorem at the stack boundary. In addition
to reading back each doubleword, the caller can keep the exact DTB, ELF
and global memory spans and recover the one-byte iterator flag even if
the seven padding bytes in the last doubleword are unknown. -/

namespace M0.Runtime.Allocation.Processors.Buffer
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node.Cpus M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {b : BootConfig} {m : Memory} {r : RegMap} {i : Nat} {st u : Bytes} {q : State}

/-- Every store is covered by the stack span at the head of memory. -/
private theorem loopRest {allowHigh : Bool} (p : Plan b allowHigh) (space : Work m) (h : Regs r 0) (hi : i ≤ 10)
    (trace : program.run b.ram copyPC ⟨r,m⟩ i =
      some ((if i < 10 then copyPC else copyExit),q)) : Pack.SameRest m q.mem := by
  induction i generalizing q with
  | zero =>
    obtain rfl : (⟨r,m⟩ : State) = q := (Prod.mk.inj (Option.some.inj trace)).2
    exact fun s _ e => ⟨s,e⟩
  | succ i ih =>
    obtain ⟨v,run,regs,_,mem⟩ := loop p space h (i := i) (by omega)
    have rest := ih (by omega) run
    change i < 10 at hi
    rw [ite_eq_left hi] at run
    obtain ⟨⟨x,read⟩,cell⟩ := cells space hi
    have sourceEnd : source.toNat + 80 = target.toNat := by decide +kernel
    have loc := (offsets hi).2
    have live := mem.keep read (Or.inr (by omega))
    have nextState := transfer run (first (k := 0) (step p regs hi live (mem.has cell)) rfl)
    rw [trace] at nextState
    have eq := (Prod.mk.inj (Option.some.inj nextState)).2
    rw [eq]
    apply rest.trans
    refine Pack.SameRest.store _ _ _ ?_
    have hd := (offsets hi).1
    have fixed : target.toNat = (KA.highPA sp).toNat + 144 := by decide +kernel
    simp only [View.Interval.inside]
    omega

private theorem runRest {allowHigh : Bool} (p : Plan b allowHigh) (space : Work m) (hs : r.get 2 = sp) (arg : r.get 8 = src)
    (trace : program.run b.ram startPC ⟨r,m⟩ 21 = some (KA.fdtChild,q)) : Pack.SameRest m q.mem := by
  have head := enter b.ram hs arg m
  have init : Regs (initial r) 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,mid,regs,_,_⟩ := loop p space init (Nat.le_refl _)
  have safe := loopRest p space init (Nat.le_refl _) mid
  have last := exit b.ram regs v.mem
  have full := transfer head (transfer (show program.run b.ram copyPC ⟨initial r,m⟩ 10 =
    some (copyExit,v) from mid) last)
  rw [trace] at full
  have eq := (Prod.mk.inj (Option.some.inj full)).2
  rw [eq]
  exact safe

theorem Moved.read (h : Moved (memory st m) (memory u m) 10) (k : Nat) (hk : k < 10) :
    Early.read u (0x3db0+8*k) 8 = Early.read st (0x3d60+8*k) 8 := by
  have off := offsets hk
  have src : source.toNat = initStackPA.toNat + 0x3d60 := by decide +kernel
  have dst : target.toNat = initStackPA.toNat + 0x3db0 := by decide +kernel
  have len : 0x3e00 ≤ initStackSize := by decide +kernel
  obtain ⟨v,load,store⟩ := h.copy k hk
  have head {s : Bytes} {a : PAddr} (w : Word (memory s m) a 8 v)
      (j : Nat) (size : j + 8 ≤ 0x3e00) (pos : a.toNat = initStackPA.toNat + j) :
      Early.read s j 8 = v := by
    have hit : (Span.mk initStackPA initStackSize s).covers a 8 = true := by
      simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq,pos]
      omega
    have eq := (head_word hit).mp w
    simp only [Span.read,Span.offset,pos,Nat.add_sub_cancel_left] at eq
    exact eq
  exact (head store _ (by omega) (by omega)).trans (head load _ (by omega) (by omega)).symm

theorem Moved.flag (h : Moved (memory st m) (memory u m) 10) : u 0x3df8 = st 0x3da8 := by
  have eq := congrArg (fun v : BitVec (8*8) => nthByte v 0) (h.read 9 (by decide))
  rw [nth_read _ _ _ _ (by decide),nth_read _ _ _ _ (by decide)] at eq
  exact eq

theorem copied {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (gp : bootGP r) (arg : r.get 8 = src)
    (h : Held b (memory st m)) :
    ∃ t u, program.run b.ram startPC (Node.frame r st m) 21 = some (KA.fdtChild,Node.frame t u m) ∧
      Child t ∧ Held b (memory u m) ∧ Moved (memory st m) (memory u m) 10 := by
  have space : Work (memory st m) := StackHead.work ⟨st,m,rfl⟩
  obtain ⟨⟨t,mem⟩,trace,child,_,held,moved⟩ := run p space hs gp arg h
  obtain ⟨u,eq⟩ := runRest p space hs arg trace st m rfl
  change mem = memory u m at eq
  subst mem
  exact ⟨t,u,trace,child,held,moved⟩

end M0.Runtime.Allocation.Processors.Buffer
