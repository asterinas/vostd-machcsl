import M0.Runtime.Metadata.DescriptorLoop
import M0.Runtime.Metadata.DescriptorCall

/-! Compose allocator setup, return and the full initialization loop.
Supply the descriptor bytes from the physical pool. No assumption is
made about previous contents, including the untouched word at +48. -/

namespace M0.Runtime.Metadata.Descriptor
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions.Normalize
open Allocation Blocks FrameMeta

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : BootConfig} {a : PAddr} {i j : Nat} {m t u : Memory} {r : RegMap}

open Iris Iris.BI Iris.ProofMode

variable {s t₀ out : State}

theorem above (p : Plan b) : Input.Tail.apPA.toNat ≤ (selectedCursor b).tail.toNat := by
  unfold selectedCursor
  split
  · have addr : (descriptorCursor b).tail.toNat = metaStart b :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt p.capacity.low (by decide))
    rw [addr,Input.Tail.apStart b]
    unfold metaStart copyStart copiesStart
    omega
  · rename_i short
    have pos : 0 < bytesFor b.ram := Nat.mul_pos (countBounds p.valid).1 (by decide)
    have cap := p.capacity.2.resolve_left short
    have before := p.layout.blob
    have top := p.valid.top
    change b.dtbStart < (layoutFor b).dtbEnd at before
    have upper : (layoutFor b).dtbEnd < b.ram.limit := p.layout.after
    have first : Input.Tail.apPA.toNat ≤ 2^32 := by decide +kernel
    change Input.Tail.apPA.toNat ≤ (Pools.highStart (layoutFor b)).toNat
    rw [Pools.highStart,BitVec.toNat_ofNat]
    change Input.Tail.apPA.toNat ≤ (if b.dtbStart - 2^32 < b.ram.limit - max (layoutFor b).dtbEnd (2^32) then
      max (layoutFor b).dtbEnd (2^32) else if 2^32 < b.dtbStart then 2^32 else 0) % 2^64
    change bytesFor b.ram ≤ max (b.dtbStart - 2^32)
      (b.ram.limit - max (layoutFor b).dtbEnd (2^32)) at cap
    split
    · omega
    split <;> omega

def spanFor (b : BootConfig) (xs : Bytes) : Span :=
  ⟨(selectedCursor b).tail,bytesFor b.ram,xs⟩

def extend (b : BootConfig) (s : State) (xs : Bytes) : State :=
  ⟨s.regs,spanFor b xs :: s.mem⟩

private theorem miss (p : Plan b) (xs : Bytes) (q : PAddr) (n : Nat)
    (lo : q.toNat < Input.Tail.apPA.toNat := by decide +kernel) :
    (spanFor b xs).covers q n ≠ true := by
  have lt := Nat.lt_of_lt_of_le lo (above p)
  intro hit
  exact Nat.not_le_of_gt lt (View.inside_iff.mpr hit).1

theorem Resume.extend (h : Resume b s) (p : Plan b) (xs : Bytes) :
    Resume b (Descriptor.extend b s xs) := by
  obtain ⟨stack,limReg,start,slot,whole,lock,active,base,lim,second,high,cursor,last⟩ := h
  obtain ⟨v,slot⟩ := slot
  refine ⟨stack,limReg,(cons_word (miss p xs _ _)).mpr start,
    ⟨v,(cons_word (miss p xs _ _)).mpr slot⟩,?_,(cons_word (miss p xs _ _)).mpr lock,
    (cons_word (miss p xs _ _)).mpr active,(cons_word (miss p xs _ _)).mpr base,
    (cons_word (miss p xs _ _)).mpr lim,(cons_word (miss p xs _ _)).mpr second,
    (cons_word (miss p xs _ _)).mpr high,(cons_word (miss p xs _ _)).mpr cursor,
    (cons_word (miss p xs _ _)).mpr last⟩
  intro z mem hit
  rcases List.mem_cons.mp mem with rfl | rest
  · exact absurd hit (miss p xs _ _)
  exact whole z rest hit

theorem AtLoop.span {xs : Bytes} (entry : AtLoop b (extend b s xs) t₀) (p : Plan b) :
    ∃ rest, t₀.mem = spanFor b xs :: rest := by
  rcases entry.writes with ⟨_,w⟩ | ⟨_,w⟩
  · rw [w]
    unfold Allocation.returned Allocation.locked
    simp only [extend,put,
      ite_eq_right (miss p xs metaFrame.slot 8),ite_eq_right (miss p xs Report.alloc 4),
      ite_eq_right (miss p xs bump 8),
      ite_eq_right (miss p xs Report.alloc 1)]
    exact ⟨_,rfl⟩
  · rw [w]
    unfold Fallback.highMem Allocation.locked
    simp only [extend,put,
      ite_eq_right (miss p xs metaFrame.slot 8),ite_eq_right (miss p xs Report.alloc 4),
      ite_eq_right (miss p xs (Report.alloc+0x38) 8),
      ite_eq_right (miss p xs Report.alloc 1)]
    exact ⟨_,rfl⟩

theorem Region.storage (g : Region b (selectedCursor b).tail) (xs : Bytes) (m : Memory) :
    Storage b (selectedCursor b).tail (spanFor b xs :: m) := by
  intro k hk l hl _
  refine ⟨_,(head_word (s := spanFor b xs) ?_).mpr rfl⟩
  simp only [Span.covers,spanFor,Bool.and_eq_true,decide_eq_true_eq,g.offset hk hl]
  have := used b
  omega

/-- Snapshot after exactly n completed iterations, including the unchanged
suffix of a partially initialized allocation. -/
structure Through (b : BootConfig) (s : State) (xs : Bytes) (out : State) (n : Nat) : Prop where
  bound : n ≤ frameCount b.ram
  execution : ∃ t, AtLoop b (extend b s xs) t ∧
    Initialized b (selectedCursor b).tail t.mem out.mem n
  stack : out.regs.get 2 = metaSP
  limit : out.regs.get 18 = b.limit
  pages : out.regs.get 9 = Descriptor.pages b
  physical : out.regs.get 11 = (selectedCursor b).tail
  current : out.regs.get 12 = ptr (selectedCursor b).tail n
  stop : out.regs.get 13 = stopPtr (selectedCursor b).tail b
  fields : Fields b out.mem (remainingLow b).tail 0 (remainingHigh b).tail metaFrame
  gp : out.regs.get 3 = s.regs.get 3
  s0 : out.regs.get 8 = s.regs.get 8

abbrev Done (b : BootConfig) (s : State) (xs : Bytes) (out : State) :=
  Through b s xs out (frameCount b.ram)

def nextPC (b : BootConfig) (n : Nat) := if n < frameCount b.ram then loopPC else exitPC

theorem runThrough {xs : Bytes} {n : Nat} (p : Plan b) (entry : AtLoop b (extend b s xs) t₀)
    (g : Region b (selectedCursor b).tail)
    (bound : n ≤ frameCount b.ram) (ok : (selectedCursor b).tail.toNat + 64 * n ≤ linearLimit) :
    ∃ out, program.run b.ram loopPC t₀ n = some (nextPC b n,out) ∧ Through b s xs out n := by
  have regs : Live b (selectedCursor b).tail 0 t₀.regs :=
    ⟨entry.sentinel,by rw [ptr]; simpa using entry.current,entry.stop⟩
  have space : Storage b (selectedCursor b).tail t₀.mem := by
    obtain ⟨rest,eq⟩ := entry.span p
    rw [eq]
    exact g.storage xs rest
  obtain ⟨out,steps,live,keep,init⟩ := run g space regs bound ok
  refine ⟨out,steps,bound,⟨_,entry,init⟩,(keep 2 (by decide)).trans entry.stack,
    (keep 18 (by decide)).trans entry.limit,(keep 9 (by decide)).trans entry.pages,
    (keep 11 (by decide)).trans entry.physical,live.current,live.stop,?_,
    (keep 3 (by decide)).trans entry.gp,(keep 8 (by decide)).trans entry.s0⟩
  have f := entry.fields
  refine ⟨init.has f.stack,init.whole f.whole,init.keep f.flag ?_,init.keep f.active ?_,
    init.keep f.base ?_,init.keep f.limit ?_,init.keep f.second ?_,init.keep f.high ?_,
    init.keep f.cursor ?_,init.keep f.last ?_⟩
  all_goals exact Or.inr (Nat.le_trans (by decide +kernel) (above p))

end M0.Runtime.Metadata.Descriptor
