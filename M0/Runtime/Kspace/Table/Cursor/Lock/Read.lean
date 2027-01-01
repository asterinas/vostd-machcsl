import M0.Runtime.Kspace.Table.Cursor.Lock.Enter
import M0.Runtime.Kspace.Table.AllocEntry.Read
import M0.Runtime.Kspace.Table.Lock.Link

/-! After successful acquisition only live nodes continue to the
recursive lock. The deletion flag and level are independent bytes
below the atomic word. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (Read)

variable {b : BootConfig} {s t u v : State} {a root limit first : PAddr}
    {d : Nat} {x y : BitVec 32} {m n : Memory}

open PadIntegral (core move literal)

variable {source lo hi baseVA : PAddr}

abbrev Acquired (b : BootConfig) (s t : State) (a : PAddr) (x : BitVec 32) (d : Nat) (source : PAddr) :=
  Table.Lock.Post (called s a d source) t (field b a) x

def grabbed (t : State) (a : PAddr) := t.set 22 (Slot.va a 0)
def checked (t : State) (a : PAddr) := (grabbed t a).set 10 0
def stored (t : State) (a : PAddr) (d : Nat) : State :=
  ⟨(checked t a).regs,put (physical (New.sp d + 128)) 8 (Slot.va a 0) t.mem⟩
def identified (t : State) (a limit : PAddr) (d : Nat) :=
  (stored t a d).set 8 (Cursor.level limit)

theorem adjustRun (out : Acquired b s t a x d source) :
    Early.run resumePC t adjust imageBank = some (deletedPC,grabbed t a) := by
  apply Instruction.link (ops := rv_ops% adjust) (by kernel_rfl)
  erw [move (Slot.va a 0) (by exact out.frame)]
  rfl

theorem saveRun (h : ReadyAt b s a limit x d source lo hi) (out : Acquired b s t a x d source) :
    Early.run branchPC (checked t a) (branch ++ save) imageBank = some (levelPC,stored t a d) := by
  have slot := h.layout.slot 128
  have ptr : t.regs.get 2 = New.sp d := (out.keeps 2 (by decide)).trans h.stack
  apply Instruction.link (ops := rv_ops% (branch ++ save)) (by kernel_rfl)
  erw [PadIntegral.branch (dest := savePC) true (by decide +kernel) (by rfl) (by kernel_rfl),
    Segment.store (op := .sd) (va := New.sp d + 128) slot.1.1
      (out.writes.has (h.space slot.1.2)) (Slot.va a 0) (by exact congrArg (· + 128) ptr)]
  rfl

theorem writes (t : State) (a limit : PAddr) (d : Nat) : Writes t.mem
    (identified t a limit d).mem (physical (New.sp d + 128)) 8 :=
  Writes.store t.mem _ _ _

theorem alive (h : ReadyAt b s a limit x d source lo hi) (out : Acquired b s t a x d source) (p : Plan b) :
    Word (grabbed t a).mem (Slot.pa b a 0 + 2) 1 0 := by
  have pos : (Slot.pa b a 0 + 2).toNat = (Slot.pa b a 0).toNat + 2 :=
    Slot.fieldNat (i := 2) (h.frame.paAligned p 0 (by decide)) (by decide)
  exact out.writes.keep h.alive (.inr (by rw [fieldAt p h.frame,pos]; omega))

theorem levelWord (h : ReadyAt b s a limit x d source lo hi) (out : Acquired b s t a x d source) (p : Plan b) :
    Word (stored t a d).mem (Slot.pa b a 0 + 3) 1 (byteLevel limit) := by
  have pos : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  have below : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  have hi := h.frame.afterDataAt p 0 (by decide)
  have lo := h.saved
  exact (writes t a limit d).keep (out.writes.keep h.level
    (.inr (by rw [fieldAt p h.frame,pos]))) (.inl (by omega))

theorem fieldPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : ReadyAt b s a limit x d source lo hi) (out : Acquired b s t a x d source) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg resumePC (t.own cpu)
      fieldRows testPC ((identified t a limit d).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have adj := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (adjustRun out)
  have flag := AllocEntry.loadField (rsw := rsw) (s := grabbed t a) 2 cpu hc p cov ram h.frame
    deletedPC deleted 22 10 rfl (alive h out p)
  have go := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (saveRun h out)
  have order := AllocEntry.loadLevel (rsw := rsw) (s := stored t a d) cpu hc p cov ram h.frame
    levelPC levelRow 22 8 rfl (levelWord h out p)
  have extend : (byteLevel limit).setWidth 64 = Cursor.level limit := by
    unfold byteLevel Cursor.level; split <;> decide +kernel
  rw [extend] at order
  exact ((adj.append flag).append go).append order

end M0.Runtime.Kspace.Table.Cursor.Lock
