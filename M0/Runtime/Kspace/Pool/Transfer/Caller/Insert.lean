import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! The spill at offset zero is below all seven saved words. Each
insertion starts with its index in s3, the stride in s4 and the
next physical address in s2. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {α : Type} {w : Model α} {x y : α} {r : RegMap} {s t : State} {d k i : Nat}
    {a : PAddr}

structure Iteration (w : Model α) (x : α) (d k : Nat) (r : RegMap) (s : State) (a : PAddr)
    (i : Nat) : Prop extends Live w x r d s where
  dest : s.regs.get 8 = w.dst
  shift : s.regs.get 9 = ord (k-17)
  address : s.regs.get 18 = a
  index : s.regs.get 19 = ord i
  stride : s.regs.get 20 = Buddy.size 17

theorem setup (h : Accepted w x d k r s a) (room : Room w.reserve d k) :
    Iteration w x d k r (prepared s d k) a 1 ∧ Effect s.mem (prepared s d k).mem d := by
  have write := Writes.store s.mem (physical (frame (Stack.addr d))) 8 0
  have low := room.frame.low
  have lo := room.lower
  obtain ⟨holds,edit⟩ := stackEdit w room h.holds write (by omega) (by omega)
  refine ⟨⟨⟨h.stack,h.caller,?_,?_,edit.space h.space,holds⟩,h.dst,rfl,h.addr,rfl,rfl⟩,edit⟩
  · intro j hj
    have keep := h.upper j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep
  intro j hj
  have mem : frame (Stack.addr d) + j.2.signExtend 64 ∈ places (Stack.addr d) :=
    List.mem_map_of_mem (f := fun c : BitVec 5 × BitVec 12 =>
      frame (Stack.addr d) + c.2.signExtend 64) hj
  have start := room.frame.start
  have bounds := of_decide_eq_true (List.all_eq_true.mp room.frame.bounds _ mem)
  exact ⟨(h.saved j hj).1,write.keep (h.saved j hj).2 (.inl (by omega))⟩

def queued (s : State) (dst a : PAddr) :=
  let u := ((s.set 12 17).set 10 dst).set 11 a
  (u.set 1 (rv_pc% KA.balanceToLocal [35])).set 1 countPC

theorem loopRun (h : Iteration w x d k r s a i) :
    Early.run loopPC s loop imageBank = some (KA.localInsertChunk,queued s w.dst a) ∧
    Iteration w x d k r (queued s w.dst a) a i := by
  refine ⟨?_,⟨h.toLive.change (t := queued s w.dst a) rfl rfl ?_,h.dest,h.shift,
    h.address,h.index,h.stride⟩⟩
  · apply Instruction.link (ops := rv_ops% loop) (by kernel_rfl)
    erw [PadIntegral.literal 17,PadIntegral.move w.dst (by exact h.dest),
      PadIntegral.move a (by exact h.address)]
    kernel_rfl
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF} (m : Machine p w)
include m

theorem preparePath (h : Accepted w x d k r s a) (room : Room w.reserve d k)
    (small : k < 32) (big : 18 ≤ k) (aligned : a.toNat % Buddy.chunkBytes k = 0) :
    Exec p largePC s loopPC (prepared s d k) := by
  have load := m.linear (largeRun h small) (by
    intro j hj
    simp only [Transfer.rows,code,List.map_append,List.mem_append] at hj ⊢
    grind only)
  have move := Buddy.shiftAt p.cpu m.config m.access shiftPC 10 11 10 shiftRow
    (s := loaded s k) (v := Buddy.size k) (Buddy.shift_eq small)
  have shift : Exec p shiftPC (loaded s k) alignPC (shifted s k) := by
    apply Replay.Program.embedTransition move
    intro j hj
    exact m.calls.code (by simp only [Transfer.rows,List.mem_append]; grind only)
  have check := m.linear (alignRun h room small big aligned) (by
    intro j hj
    simp only [Transfer.rows,code,List.map_append,List.mem_append] at hj ⊢
    grind only)
  exact (load.trans shift).trans check

theorem insertPath (h : Iteration w x d k r s a i) (room : Room w.reserve d k)
    (send : w.insert x a 17 y) :
    ∃ t, Exec p loopPC s countPC t ∧ Iteration w y d k r t a i ∧ Effect s.mem t.mem d := by
  obtain ⟨run,call⟩ := loopRun h
  have first := m.linear run (by
    intro j hj
    simp only [Transfer.rows,code,List.map_append,List.mem_append] at hj ⊢
    grind only)
  have args : Args (queued s w.dst a) w.dst a (Stack.addr (d-64)) 17 :=
    ⟨h.stack.trans room.frame.position,rfl,rfl,rfl⟩
  have lo := room.lower
  have hi := room.upper
  have al := room.aligned
  obtain ⟨t,path,done⟩ := m.calls.insert send (by decide) (d := d-64) (by omega) (by omega)
    (by omega) call.holds call.space args
  have ra : jumpPc ((queued s w.dst a).regs.get 1) = countPC := by
    change jumpPc countPC = countPC
    decide +kernel
  rw [ra] at path
  exact ⟨t,first.trans path,⟨call.toLive.back room done,
    (done.regs 8 (by decide)).trans call.dest,(done.regs 9 (by decide)).trans call.shift,
    (done.regs 18 (by decide)).trans call.address,(done.regs 19 (by decide)).trans call.index,
    (done.regs 20 (by decide)).trans call.stride⟩,done.effect.weaken (by omega)⟩

end M0.Runtime.Kspace.Pool.Transfer.Caller
