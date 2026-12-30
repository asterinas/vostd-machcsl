import M0.Runtime.FrameAllocator.Insertion.EntryCode
import M0.Runtime.Metadata.Borrow.Proof
import M0.Runtime.Metadata.Steps
import Batteries.Tactic.OpenPrivate

/-! Parametric entry through the first get_slot return, before
claiming the free descriptor. The callee saves the caller's
registers and keeps the destination table pointer in s11. -/
namespace M0.Runtime.FrameAllocator.Insertion.Entry
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Metadata Metadata.Borrow Allocation
open PadIntegral (Read core branch move load literal)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure Ready (s : State) (lo base sp : PAddr) (k : Nat) : Prop where
  ptr : s.regs.get 2 + (-192) = sp
  set : s.regs.get 10 = base
  addr : s.regs.get 11 = lo
  order : s.regs.get 12 = BitVec.ofNat 64 k
  small : k < 32
  aligned : lo.toNat % Buddy.chunkBytes k = 0
  space : Walk.StackSpace s.mem
  stack : Stack sp

structure Post (s t : State) (lo base sp : PAddr) (k : Nat) : Prop where
  spAt : t.regs.get 2 = sp
  gp : t.regs.get 3 = s.regs.get 3
  cursor : t.regs.get 9 = Unused.cursor lo
  addr : t.regs.get 11 = Slot.va lo 5
  unused : t.regs.get 12 = -1
  order : t.regs.get 18 = BitVec.ofNat 64 k
  bytes : t.regs.get 19 = Buddy.size k
  set : t.regs.get 27 = base
  saved : Callee.Frame.Saved 192 sp s.regs t.mem
  space : Walk.StackSpace t.mem
  trace : ∃ m, Writes s.mem m (first sp) 104 ∧ Writes m t.mem (physical (dst sp)) 16

/-- The SLL result is the chunk size. Subtracting one selects exactly
    its low 12+k address bits, independently of the allocator layout. -/
theorem alignedMask {lo : PAddr} {k : Nat} (small : k < 32)
    (aligned : lo.toNat % Buddy.chunkBytes k = 0) :
    (Buddy.size k - 1) &&& lo = 0 := by
  have power : Buddy.chunkBytes k = 2^(k+12) := by
    rw [Nat.pow_add]; rfl
  have pos : 1 ≤ Buddy.size k := by
    apply BitVec.le_def.mpr
    rw [Buddy.size_nat small,power]
    exact Nat.two_pow_pos _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_sub_of_le pos,Buddy.size_nat small,
    power,Nat.and_comm]
  rw [power] at aligned
  exact (Nat.and_two_pow_sub_one_eq_mod lo.toNat (k+12)).trans aligned

def initial (s : State) (base sp : PAddr) := ((Callee.Frame.pushed 192 sp s).set 27 base).set 10 4096

def shifted (s : State) (base sp : PAddr) (k : Nat) := (initial s base sp).set 19 (Buddy.size k)

def called (p : PAddr) (s : State) (base sp : PAddr) (k : Nat) : State :=
  let r := (shifted s base sp k).regs
  let r := ((r.set 10 0).set 18 (BitVec.ofNat 64 k)).set 10 (dst sp)
  ⟨r.set 1 (p+60),put (physical (dst sp)) 8 0 (initial s base sp).mem⟩

def resolved (s : State) (lo : PAddr) :=
  ((((s.set 10 0).set 9 (Unused.cursor lo)).set 11 (Slot.va lo 5)).set 12 (-1))

variable {s t : State} {p base sp lo : PAddr} {k : Nat} {b : BootConfig} {c : Code}

theorem start (link : Linked p c) (h : Ready s lo base sp k) :
    Early.run p s (c.push ++ c.setup) imageBank = some (p+32,initial s base sp) := by
  have save := Callee.Frame.run (s := s) link.push h.ptr h.space h.stack.layout
  refine Early.run_chain save ?_
  apply Instruction.link link.setup
  unfold setupOps Callee.Frame.pushed
  erw [move base (by exact h.set),core 10 4096]
  rfl

theorem pushWrites (s : State) (base : PAddr) (stack : Stack sp) :
    Writes s.mem (initial s base sp).mem (first sp) 104 :=
  Callee.Frame.footprint s stack.layout

theorem maskWrites (p : PAddr) (s : State) (base sp : PAddr) (k : Nat) :
    Writes (initial s base sp).mem (called p s base sp k).mem (physical (dst sp)) 16 :=
  (Writes.store (initial s base sp).mem (physical (dst sp)) 8 0).widen (Nat.le_refl _) (by omega)

theorem setupRun (link : Linked p c) (h : Ready s lo base sp k) :
    Early.run (p+36) (shifted s base sp k) c.check imageBank =
      some (Resolve.entry,called p s base sp k) := by
  have mask : Buddy.size k + (-1) &&& s.regs.get 11 = 0 := by
    rw [h.addr,← BitVec.sub_eq_add_neg]
    exact alignedMask h.small h.aligned
  have slot := (pushWrites s base h.stack).has (h.stack.place h.space (dst sp))
  apply Instruction.link link.check
  unfold checkOps shifted Early.State.set
  erw [Steps.addi (Buddy.size k + (-1)),Segment.mask 0 (by exact mask),
    Segment.store (op := .sd) h.stack.mask slot 0,
    branch false link.badAlignment (by rfl) rfl,
    move (BitVec.ofNat 64 k) (by exact h.order),Steps.addi (dst sp),
    M0.Runtime.Metadata.Borrow.call Resolve.entry link.call]
  erw [RegMap.set_set_same,RegMap.set_set_same]
  rfl

theorem ready (link : Linked p c) (h : Ready s lo base sp k)
    (pub : Track.Published (Track.region b) s.mem) (f : Slot.Frame b lo) :
    Resolve.Ready b (called p s base sp k) (dst sp) lo (p+60) := by
  have push := pushWrites s base h.stack
  have mask := maskWrites p s base sp k
  have after {q len x} (w : Report.Word s.mem q len x)
      (above : initRoPA.toNat ≤ q.toNat := by decide +kernel) :
      Report.Word (called p s base sp k).mem q len x :=
    mask.keep (push.keep w (.inl (Nat.le_trans h.stack.below above)))
      (.inl (Nat.le_trans h.stack.scratch above))
  exact ⟨rfl,link.even,rfl,h.addr,f.aligned,⟨after pub.beginAt,after pub.endAt⟩,
    h.stack.output (fun hit => mask.has (push.has (h.space hit)))⟩

theorem resumeRun (link : Linked p c) (spAt : t.regs.get 2 = sp)
    (hit : Resolve.Found t.mem (dst sp) lo) :
    Early.run (p+60) t c.resume imageBank = some (p+76,resolved t lo) := by
  apply Instruction.link link.resume
  unfold resumeOps
  erw [load (op := .lbu) (x := 0) hit.1 (congrArg (·+16) spAt),
    branch false link.badPointer (by rfl) rfl,
    load (op := .ld) (x := Unused.cursor lo) hit.2
      (by erw [spAt,show dst sp = sp+16 from rfl,BitVec.add_assoc]; rfl),
    Steps.addi (Slot.va lo 5),literal (-1)]
  rfl

theorem post (h : Ready s lo base sp k)
    (out : Resolve.Post b (called p s base sp k) t (dst sp) lo) :
    Post s (resolved t lo) lo base sp k := by
  have first := pushWrites s base h.stack
  have second := (maskWrites p s base sp k).trans out.writes
  exact ⟨out.keeps 2 (by decide),out.keeps 3 (by decide),rfl,rfl,rfl,
    out.keeps 18 (by decide),out.keeps 19 (by decide),out.keeps 27 (by decide),
    (Callee.Frame.saved (s := s) h.space h.stack.layout).keep second h.stack.separated,
    fun hit => second.has (first.has (h.space hit)),_,first,second⟩

theorem runAfter (link : Linked p c) (h : Ready s lo base sp k)
    (pub : Track.Published (Track.region b) s.mem) (f : Slot.Frame b lo) :
    ∃ t, Early.run (p+36) (shifted s base sp k) (after c) imageBank =
      some (p+76,t) ∧ Post s t lo base sp k := by
  obtain ⟨t,exec,out⟩ := Resolve.run (ready link h pub f)
  rw [Resolve.trace_hit f] at exec
  have last := resumeRun link (t := t) (out.keeps 2 (by decide)) (out.hit f)
  exact ⟨_,Early.run_chain (Early.run_chain (setupRun link h) exec) last,post h out⟩

open Iris

theorem path [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (link : Linked p c) (h : Ready s lo base sp k) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b lo) :
    ∃ t, Binary.path phys K cpu cfg p (s.own cpu) (rows p c) (p+76) (t.own cpu) ∧
      Post s t lo base sp k := by
  have save := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (start link h)
  have shift := Buddy.shift cpu hc access (p+32) 19 c.shift (s := initial s base sp) (k := k)
    rfl h.order h.small link.shift link.loc (by decide) link.npc
  rw [BitVec.add_assoc,show (32 : PAddr)+4 = 36 from rfl] at shift
  obtain ⟨t,exec,out⟩ := runAfter link h pub f
  have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  exact ⟨_,(save.append shift).append finish,out⟩

end M0.Runtime.FrameAllocator.Insertion.Entry
