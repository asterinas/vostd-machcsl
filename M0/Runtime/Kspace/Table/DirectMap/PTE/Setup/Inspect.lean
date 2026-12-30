import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Flags
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Store

/-! Read the descriptor through its live guard. The final byte load
itself uses the mapped descriptor rule instead of the stack bank. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {l : Page} {a guard pte idx : PAddr} {m : Memory}

variable {old pa va : PAddr} {i : Nat}

def fetched (s : State) (d : Nat) (l : Page) (pa : PAddr) :=
  obtained (current s d l pa) d l

def staged (s : State) (d : Nat) (l : Page) (pa : PAddr) :=
  written (fetched s d l pa) d l pa

def located (s : State) (a : PAddr) := s.set 15 (Slot.va a 0)

def inspected (s : State) (a : PAddr) (l : Page) (d : Nat) (pa : PAddr) :=
  (located (staged s d l pa) a).set 17 ((l.level).setWidth 64)

def finalState (s : State) (a : PAddr) (l : Page) (d : Nat) (pa : PAddr) : State :=
  ⟨(inspected s a l d pa).regs,localBytes (pushed s d).mem d l pa⟩

theorem stagedEdits (h : Ready b s a d l old pa i va) :
    Writes s.mem (staged s d l pa).mem (physical (sp d)) 48 :=
  (h.layout.pushEdit s).trans (h.layout.inside (h.layout.init (pushed s d).mem l pa))

theorem guardRun (h : Ready b s a d l old pa i va) :
    Early.run guardPC (staged s d l pa) Setup.guard imageBank =
      some (levelPC,located (staged s d l pa) a) := by
  have desc := h.layout.descriptor h.descriptor (stagedEdits h)
  apply Instruction.link (ops := rv_ops% Setup.guard) (by kernel_rfl)
  erw [Segment.deref desc]
  rfl

theorem prepareRun (h : Ready b s a d l old pa i va) (bytes : Flags (current s d l pa).mem d) :
    Early.run entry s prepare imageBank = some (levelPC,located (staged s d l pa) a) := by
  have space : Walk.StackSpace (fetched s d l pa).mem :=
    fun ok => (h.layout.pushEdit s).has (h.space ok)
  have put := saveItemRun (s := fetched s d l pa) (l := l) (pa := pa) h.layout space rfl rfl rfl
  have fields := saveFlagsRun (s := fetched s d l pa) h.layout space rfl rfl rfl rfl l pa
  exact Early.run_chain (Early.run_chain (prefixRun h) (flagsRun h bytes))
    (Early.run_chain (Early.run_chain put fields) (guardRun h))

theorem descriptorLevel (h : Ready b s a d l old pa i va) (p : Plan b) :
    Word (located (staged s d l pa) a).mem (Slot.pa b a 0 + 3) 1
      (l.level) := by
  have goes := h.frame.afterDataAt p 0 (by decide)
  have above : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (h.frame.paAligned p 0 (by decide)) (i := 3) (by decide)
  have low := h.layout.high
  have stack : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  exact (stagedEdits h).keep h.level (.inl (by omega))

theorem confirmRun (h : Ready b s a d l old pa i va) :
    Early.run confirmPC (inspected s a l d pa) confirm imageBank =
      some (exitPC,finalState s a l d pa) := by
  have space : Walk.StackSpace (inspected s a l d pa).mem :=
    fun ok => (stagedEdits h).has (h.space ok)
  have field := Invoke.single h.layout.localRoom space 7
  have value : Store.sb.value ((l.level).setWidth 64) =
      l.level := by
    cases l with
    | base => rfl
    | large x => cases x <;> rfl
  have eq : bcond .BNE ((l.level).setWidth 64) l.tag = false := by
    cases l with
    | base => decide +kernel
    | large x => cases x <;> decide +kernel
  apply Instruction.link (ops := rv_ops% confirm) (by kernel_rfl)
  erw [Segment.store (op := .sb) (va := sp d + 7) field.ok field.space
      (l.level) (by rfl) (by exact value),
    PadIntegral.branch (dest := mismatchPC) false (by decide +kernel) (by exact eq) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
