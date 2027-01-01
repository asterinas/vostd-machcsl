import M0.Runtime.Kspace.Table.Cursor.Lock.Spec
import M0.Runtime.Kspace.Table.Cursor.New.Push
import M0.Runtime.Metadata.Borrow.Slot.Field
import M0.Runtime.Kspace.Pool.Detach.Count
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! Retrieve the token and call the descriptor lock. The mask
selects the descriptor base of an aligned physical page. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (Read)

variable {b : BootConfig} {s t u v : State} {a root limit first : PAddr}
    {d : Nat} {x y : BitVec 32} {m n : Memory}

variable {source lo hi baseVA : PAddr}

open PadIntegral (core move literal branch)

def called (s : State) (a : PAddr) (d : Nat) (source : PAddr) :=
  let t := (s.set 9 (a >>> 6)).set 10 New.indexMask
  let t := (t.set 10 (a >>> 6)).set 10 (Slot.va a 0)
  let t := (t.set 11 (Stack.addr d + 327)).set 12 source
  (t.set 1 (PcRel.upper lockPC KA.rootLock)).set 1 resumePC

theorem enterRun (h : ReadyAt b s a limit x d source lo hi) :
    Early.run entry s enter imageBank = some (KA.rootLock,called s a d source) := by
  have add : (a >>> 6) + s.regs.get 25 = Slot.va a 0 := by
    rw [h.bias]
    exact (BitVec.add_zero _).symm
  apply Instruction.link (ops := rv_ops% enter) (by kernel_rfl)
  erw [Segment.shr (a >>> 6) (by change s.regs.get 9 >>> 6 = _; rw [h.selected]),
    PadIntegral.load (op := .ld) (x := New.indexMask) h.locals.mask
      (by exact congrArg (· + 40) h.stack),
    Segment.mask (a >>> 6) (by exact (BitVec.and_comm _ _).trans (Pool.Detach.masked h.frame.aligned)),
    Segment.add (Slot.va a 0) (by exact add),
    PadIntegral.load (op := .ld) (x := Stack.addr d + 327) h.locals.token
      (by exact congrArg (· + 48) h.stack),
    PadIntegral.load (op := .ld) (x := source) h.locals.location
      (by exact congrArg (· + 56) h.stack),
    core 1 (PcRel.upper lockPC KA.rootLock)]
  kernel_rfl

theorem ReadyAt.layout (h : ReadyAt b s a limit x d source lo hi) : New.Layout d := ⟨h.room,h.depth⟩

theorem fieldAt (p : Plan b) (f : Slot.Frame b a) :
    (field b a).toNat = (Slot.pa b a 0).toNat + 4 :=
  Slot.fieldNat (i := 4) (f.paAligned p 0 (by decide)) (by decide)

theorem high (p : Plan b) (f : Slot.Frame b a) :
    initStackPA.toNat + initStackSize ≤ (field b a).toNat := by
  have before : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  have below := f.afterDataAt p 0 (by decide)
  rw [fieldAt p f]
  omega

theorem ReadyAt.saved (h : ReadyAt b s a limit x d source lo hi) :
    (physical (New.sp d + 128)).toNat + 8 ≤ initStackPA.toNat + initStackSize := by
  have pos : (physical (New.sp d + 128)).toNat = initStackPA.toNat + (d-240+128) :=
    (h.layout.slot 128).2
  have := h.room.upper
  have := h.depth
  omega

theorem keepLocals (h : ReadyAt b s a limit x d source lo hi) (p : Plan b)
    (lock : Writes s.mem m (field b a) 4)
    (save : Writes m n (physical (New.sp d + 128)) 8) : New.FrameArgs n d source hi := by
  have step (i : Nat) (aligned : i % 8 = 0) (fits : i ≤ 56)
      {value} (read : Read imageBank s.mem (New.sp d + BitVec.ofNat 64 i) 8 value) :
      Read imageBank n (New.sp d + BitVec.ofNat 64 i) 8 value := by
    have off := (h.layout.slot i aligned (by omega)).2
    have slot := (h.layout.slot 128).2
    have held : (physical (New.sp d + BitVec.ofNat 64 i)).toNat + 8 ≤
        (physical (New.sp d + 128)).toNat := by
      change _ ≤ (physical (New.sp d + BitVec.ofNat 64 128)).toNat
      omega
    have top := high p h.frame
    have := h.saved
    exact ⟨read.1,save.keep (lock.keep read.2 (.inr (by omega))) (.inr held)⟩
  exact ⟨step 8 (by decide) (by decide) h.locals.output,step 16 (by decide) (by decide) h.locals.ending,
    step 24 (by decide) (by decide) h.locals.bias,step 32 (by decide) (by decide) h.locals.offset,
    step 40 (by decide) (by decide) h.locals.mask,step 48 (by decide) (by decide) h.locals.token,
    step 56 (by decide) (by decide) h.locals.location⟩

end M0.Runtime.Kspace.Table.Cursor.Lock
