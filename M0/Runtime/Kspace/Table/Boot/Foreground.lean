import M0.Runtime.Kspace.Table.Boot.Child
import M0.Runtime.Kspace.Table.Lock.Field
import M0.Runtime.Kspace.Table.Loop.Context
import M0.Runtime.Kspace.Refill.Frames

/-! Initialize the loop invariant from the constructor's stack saves,
the descriptor stores and the acquired lock. The return register file
uses the caller's SP. The stored values were taken after moving SP, but
the constructor does not spill SP itself. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable {img : Image} {b : BootConfig} {s t : State} {m n : Memory}
    {a q : PAddr} {x : BitVec 32} {r : RegMap} {len : Nat}

def callerRegs (r : RegMap) := (Next.tableRegs r).set 2 Next.sp

private theorem saved (h : Refill.Frames r m) : Leave.Saved (callerRegs r) Next.tableSP m := by
  intro c hit
  have legal : ∀ c ∈ Next.tableSave, Early.legal (Next.tableSP + c.2.signExtend 64) 8
      imageBank = true := by decide +kernel
  have ne : c.1 ≠ 2 := (by decide +kernel : ∀ c ∈ Next.tableSave, c.1 ≠ 2) c hit
  have mem : (Next.tableSP + c.2.signExtend 64, (Next.tableRegs r).get c.1) ∈ Next.spills r :=
    List.mem_append_left _ (List.mem_map_of_mem
      (f := fun y : BitVec 5 × BitVec 12 =>
        ((Next.tableRegs r).get 2 + y.2.signExtend 64, (Next.tableRegs r).get y.1)) hit)
  have eq : (callerRegs r).get c.1 = (Next.tableRegs r).get c.1 := by
    simp only [callerRegs,RegMap.get,RegMap.set,ite_eq_right ne]
  rw [eq]
  exact ⟨legal c hit,h _ mem⟩

private theorem below (h : Leave.Saved r Next.tableSP m) (w : Writes m n q len)
    (gap : q.toNat + len ≤ (physical Next.tableSP).toNat + 40 := by decide +kernel) :
    Leave.Saved r Next.tableSP n := by
  intro c hit
  have first : ∀ c ∈ Next.tableSave, (physical Next.tableSP).toNat + 40 ≤
      (physical (Next.tableSP + c.2.signExtend 64)).toNat := by decide +kernel
  exact ⟨(h c hit).1,w.keep (h c hit).2 (.inl (Nat.le_trans gap (first c hit)))⟩

theorem Opened.caller (out : Opened b s t a Next.tableSP x) (p : Plan b)
    (h : Client b s a Next.tableSP x) (saves : Refill.Frames r s.mem) :
    t.regs.get 8 = Slot.va a 0 ∧ Leave.Saved (callerRegs r) Next.tableSP t.mem := by
  obtain ⟨u,v,claim,clear,held⟩ := out.trace
  obtain ⟨w,z,y,guard,locked,_,rfl,_⟩ := held.trace
  have gp := (clear.keep 3 (by decide)).trans (retained p h claim).1
  have inc := (guard.primary gp).2
  obtain ⟨_,desc,args⟩ := claim.writes
  have layout : Leave.Layout Next.tableSP := by unfold Leave.Layout; decide +kernel
  have old := below ((saved saves).keep layout desc
    (Nat.le_trans (by decide +kernel) (h.ready.frame.afterDataAt p 0 (by decide)))) args
  rw [← clear.mem] at old
  have guarded := old.keep layout inc (by decide +kernel)
  have protectedFrame := guarded.keep layout locked.writes
    (Nat.le_trans (by decide +kernel) (Unlock.flag_high h.ready.frame p))
  exact ⟨(locked.keeps 8 (by decide)).trans guard.descriptor,
    below protectedFrame (Enter.setupWrites z a Next.tableSP)⟩

private theorem lockByte {y : BitVec 32} (free : y &&& 255 = 0) :
    nthByte (n := 4) (y ^^^ 1) 0 = 1 := by
  have lo : y.extractLsb' 0 8 = 0 := by
    have low := congrArg BitVec.toNat free
    rw [BitVec.toNat_and] at low
    change y.toNat &&& (2^8 - 1) = 0 at low
    rw [Nat.and_two_pow_sub_one_eq_mod] at low
    apply BitVec.eq_of_toNat_eq
    change (y.toNat >>> 0) % 2^8 = 0
    rw [Nat.shiftRight_zero,low]
  change BitVec.extractLsb' 0 8 (y ^^^ 1) = 1
  rw [BitVec.extractLsb'_xor,lo]
  rfl

theorem foreground [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (p : Plan b) (h : Client b s a Next.tableSP x) (out : Opened b s t a Next.tableSP x)
    (r : RegMap) (saves : Refill.Frames r s.mem) (region : Memset.Region b.ram a 4096)
    (root : Root img b t a Next.tableSP x) :
    owns (GF := GF) t.mem ⊢ ⌜Loop.Iteration b (callerRegs r) t a depth 256 x 4 0⌝ := by
  obtain ⟨parent,frame⟩ := out.caller p h saves
  obtain ⟨y,word,free⟩ := root.lock
  iintro Hm
  ihave %level := root.level (GF := GF) p h.ready.frame $$ Hm
  ihave %count := Lock.half (GF := GF) root.data $$ Hm
  ihave %lock := Segment.subword (GF := GF) (i := 0) (p := Claim.flag b a) word rfl
    (by decide) $$ Hm
  ipureintro
  rw [lockByte free] at lock
  refine ⟨⟨h.ready.frame,region,room,by decide +kernel,?_,parent,root.gp,?_,
    root.counter,level,lock,root.count⟩,?_,count⟩
  · rw [← stack]
    change Next.tableSP + 112 = Next.sp
    decide +kernel
  · rw [← stack]
    exact frame
  rw [← stack]
  exact root.live

end M0.Runtime.Kspace.Table.Boot
