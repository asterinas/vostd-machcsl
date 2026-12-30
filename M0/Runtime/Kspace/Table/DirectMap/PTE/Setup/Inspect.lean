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

variable {s t u v : State} {b : BootConfig} {d n : Nat} {a limit guard pte idx : PAddr} {m : Memory}

variable {old pa va : PAddr} {i : Nat}

def fetched (s : State) (d : Nat) (limit pa : PAddr) :=
  obtained (current s d limit pa) d limit

def staged (s : State) (d : Nat) (limit pa : PAddr) :=
  written (fetched s d limit pa) d limit pa

def located (s : State) (a : PAddr) := s.set 15 (Slot.va a 0)

def inspected (s : State) (a limit : PAddr) (d : Nat) (pa : PAddr) :=
  (located (staged s d limit pa) a).set 17 ((Cursor.Lock.byteLevel limit).setWidth 64)

def finalState (s : State) (a limit : PAddr) (d : Nat) (pa : PAddr) : State :=
  ⟨(inspected s a limit d pa).regs,localBytes (pushed s d).mem d limit pa⟩

theorem stagedEdits (h : Ready b s a d limit old pa i va) :
    Writes s.mem (staged s d limit pa).mem (physical (sp d)) 48 :=
  (h.layout.pushEdit s).trans (h.layout.inside (h.layout.init (pushed s d).mem limit pa))

theorem guardRun (h : Ready b s a d limit old pa i va) :
    Early.run guardPC (staged s d limit pa) Setup.guard imageBank =
      some (levelPC,located (staged s d limit pa) a) := by
  have obj := h.layout.object h.object (stagedEdits h)
  have eq : Check.guardVA limit d + 8 =
      Stack.addr d + 48 + BitVec.ofNat 64 (16 * Cursor.New.Pack.selected limit + 8) := by
    rw [Check.guardVA,BitVec.add_assoc,Check.offset,BitVec.ofNat_add]
    rfl
  have ptr : (staged s d limit pa).regs.get 9 + 0#64 =
      Stack.addr d + 48 + BitVec.ofNat 64 (16 * Cursor.New.Pack.selected limit + 8) := by
    rw [BitVec.add_zero,← eq]
    rfl
  apply Instruction.link (ops := rv_ops% Setup.guard) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) obj.guard (by exact ptr)]
  rfl

theorem prepareRun (h : Ready b s a d limit old pa i va) (bytes : Flags (current s d limit pa).mem d) :
    Early.run entry s prepare imageBank = some (levelPC,located (staged s d limit pa) a) := by
  have space : Walk.StackSpace (fetched s d limit pa).mem :=
    fun ok => (h.layout.pushEdit s).has (h.space ok)
  have put := saveItemRun (s := fetched s d limit pa) (limit := limit) (pa := pa) h.layout space rfl rfl rfl
  have fields := saveFlagsRun (s := fetched s d limit pa) h.layout space rfl rfl rfl rfl limit pa
  exact Early.run_chain (Early.run_chain (prefixRun h) (flagsRun h bytes))
    (Early.run_chain (Early.run_chain put fields) (guardRun h))

theorem descriptorLevel (h : Ready b s a d limit old pa i va) (p : Plan b) :
    Word (located (staged s d limit pa) a).mem (Slot.pa b a 0 + 3) 1
      (Cursor.Lock.byteLevel limit) := by
  have goes := h.frame.afterDataAt p 0 (by decide)
  have above : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (h.frame.paAligned p 0 (by decide)) (i := 3) (by decide)
  have low := h.layout.high
  have stack : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  exact (stagedEdits h).keep h.level (.inl (by omega))

theorem confirmRun (h : Ready b s a d limit old pa i va) :
    Early.run confirmPC (inspected s a limit d pa) confirm imageBank =
      some (exitPC,finalState s a limit d pa) := by
  have space : Walk.StackSpace (inspected s a limit d pa).mem :=
    fun ok => (stagedEdits h).has (h.space ok)
  have field := Invoke.single h.layout.localRoom space 7
  have value : Store.sb.value ((Cursor.Lock.byteLevel limit).setWidth 64) =
      Cursor.Lock.byteLevel limit := by
    unfold Cursor.Lock.byteLevel Cursor.level
    split <;> rfl
  have eq : bcond .BNE ((Cursor.Lock.byteLevel limit).setWidth 64) (first limit).tag = false := by
    unfold Cursor.Lock.byteLevel Cursor.level first
    split <;> decide +kernel
  apply Instruction.link (ops := rv_ops% confirm) (by kernel_rfl)
  erw [Segment.store (op := .sb) (va := sp d + 7) field.ok field.space
      (Cursor.Lock.byteLevel limit) (by rfl) (by exact value),
    PadIntegral.branch (dest := mismatchPC) false (by decide +kernel) (by exact eq) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
