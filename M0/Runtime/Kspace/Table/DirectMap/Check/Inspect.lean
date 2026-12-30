import M0.Runtime.Kspace.Table.DirectMap.Check.Setup
import M0.Runtime.Kspace.Table.AllocEntry.Install.Prepare

/-! Decode the descriptor address and inspect the computed slot of
the lent table. No instruction in this window stores to the table. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Check
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Cursor (wide)
open Replenish.Cycle (Output)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s t u : State} {b : BootConfig} {a root child limit : PAddr}
    {out : Output} {d : Nat}

open Pool.Transfer.Caller (andi)
variable {bank : RamBank}

def indexedAt (s : State) (a : PAddr) (i : Nat) :=
  let t := (s.set 10 (Slot.va a 0 >>> 6)).set 11 (Enter.ord i)
  let t := (t.set 10 ((Slot.va a 0 >>> 6) <<< 12)).set 10 (direct a)
  (t.set 11 (Enter.offset i)).set 10 (wordAt (direct a) i)

def testedAt (s : State) (pte : PAddr) (present : Bool) :=
  (s.set 10 pte).set 10 (if present then 1 else 0)

variable {i : Nat} {present : Bool}

theorem indexRunAt (desc : s.regs.get 10 = Slot.va a 0)
    (mask : s.regs.get 11 &&& 511 = Enter.ord i)
    (bias : s.regs.get 22 = Clear.delta) (aligned : a.toNat % 4096 = 0) :
    Early.run indexPC s index bank = some (loadPC,indexedAt s a i) := by
  have page : ((Slot.va a 0 >>> 6) <<< 12) + s.regs.get 22 = direct a := by
    rw [bias,Clear.address aligned]
  apply Instruction.link (ops := rv_ops% index) (by kernel_rfl)
  erw [Segment.shr (Slot.va a 0 >>> 6) (by exact congrArg (fun x : PAddr => x >>> 6) desc),
    andi (Enter.ord i) (by exact mask),Segment.shl ((Slot.va a 0 >>> 6) <<< 12),
    Segment.add (direct a) (by exact page),
    Segment.shl (Enter.offset i) (by exact AllocEntry.Install.shift _),
    Segment.add (wordAt (direct a) i)]
  rfl

theorem inspectRunAt (s : State) (f : Bytes) (region : Memset.Region bank a 4096)
    (desc : s.regs.get 10 = Slot.va a 0) (mask : s.regs.get 11 &&& 511 = Enter.ord i)
    (bias : s.regs.get 22 = Clear.delta) (aligned : a.toNat % 4096 = 0)
    (hi : i < 512) (flag : Enter.selected f i &&& 1 = if present then 1 else 0) :
    Early.run indexPC (Memset.lend s a 4096 f) inspect bank =
      some ((if present then presentPC else vacantPC),Memset.lend (testedAt (indexedAt s a i)
        (Enter.selected f i) present) a 4096 f) := by
  have locate := indexRunAt (s := Memset.lend s a 4096 f) (bank := bank)
    (a := a) (i := i) desc mask bias aligned
  let pte := Enter.selected f i
  have read : Early.run loadPC (indexedAt (Memset.lend s a 4096 f) a i) load bank =
      some (testPC,Memset.lend ((indexedAt s a i).set 10 pte) a 4096 f) := by
    apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
    erw [Segment.deref (Enter.loaded region hi s.mem f)]
    rfl
  have taken : bcond .BNE (if present then 1 else 0) 0 = present := by
    cases present <;> decide
  refine Early.run_chain (Early.run_chain locate read) ?_
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [andi (if present then 1 else 0) (by exact flag),PadIntegral.branch (dest := presentPC) present
    (by decide +kernel) (by exact taken) (by kernel_rfl)]
  cases present <;> rfl

theorem postAt (s : State) (a limit va pte : PAddr) (d i : Nat) (present : Bool) :
    PostAt s (testedAt (indexedAt (located s a limit d va) a i) pte present) limit i present := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d⟩ := hk
  simp only [testedAt,indexedAt,located,exposed,selectedState,State.set,RegMap.get,RegMap.set,
    ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]

/- The first request starts at direct 0. -/
theorem masked (limit : PAddr) : shifted limit &&& 511 = Enter.ord (idx limit) := by
  unfold shifted shiftedAt amount first idx
  split <;> decide +kernel

theorem idx_lt (limit : PAddr) : idx limit < 512 := by unfold idx; split <;> decide

def flagValue (limit : PAddr) : PAddr := if wide limit then 1 else 0

abbrev indexed (s : State) (a limit : PAddr) := indexedAt s a (idx limit)
abbrev tested (s : State) (pte limit : PAddr) := testedAt s pte (wide limit)

theorem indexRun (desc : s.regs.get 10 = Slot.va a 0) (bits : s.regs.get 11 = shifted limit)
    (bias : s.regs.get 22 = Clear.delta) (aligned : a.toNat % 4096 = 0) :
    Early.run indexPC s index bank = some (loadPC,indexed s a limit) :=
  indexRunAt desc (by rw [bits,masked]) bias aligned

theorem inspectRun (s : State) (f : Bytes) (region : Memset.Region bank a 4096)
    (desc : s.regs.get 10 = Slot.va a 0) (bits : s.regs.get 11 = shifted limit)
    (bias : s.regs.get 22 = Clear.delta) (aligned : a.toNat % 4096 = 0)
    (flag : Enter.selected f (idx limit) &&& 1 = flagValue limit) :
    Early.run indexPC (Memset.lend s a 4096 f) inspect bank =
      some (exitPC limit,Memset.lend (tested (indexed s a limit)
        (Enter.selected f (idx limit)) limit) a 4096 f) :=
  inspectRunAt (present := wide limit) s f region desc (by rw [bits,masked]) bias aligned
    (idx_lt limit) flag

theorem post (s : State) (a limit pte : PAddr) (d : Nat) :
    Post s (tested (indexed (located s a limit d) a limit) pte limit) limit :=
  postAt s a limit (direct 0) pte d (idx limit) (wide limit)

end M0.Runtime.Kspace.Table.DirectMap.Check
