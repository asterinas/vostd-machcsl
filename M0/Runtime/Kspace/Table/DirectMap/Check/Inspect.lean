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

def indexed (s : State) (a limit : PAddr) :=
  let t := (s.set 10 (Slot.va a 0 >>> 6)).set 11 (Enter.ord (idx limit))
  let t := (t.set 10 ((Slot.va a 0 >>> 6) <<< 12)).set 10 (direct a)
  (t.set 11 (Enter.offset (idx limit))).set 10 (wordAt (direct a) (idx limit))

def flagValue (limit : PAddr) : PAddr := if wide limit then 1 else 0

def tested (s : State) (pte limit : PAddr) := (s.set 10 pte).set 10 (flagValue limit)

theorem masked (limit : PAddr) : shifted limit &&& 511 = Enter.ord (idx limit) := by
  unfold shifted amount first idx
  split <;> decide +kernel

theorem indexRun (desc : s.regs.get 10 = Slot.va a 0) (bits : s.regs.get 11 = shifted limit)
    (bias : s.regs.get 22 = Clear.delta) (aligned : a.toNat % 4096 = 0) :
    Early.run indexPC s index bank = some (loadPC,indexed s a limit) := by
  have mask : s.regs.get 11 &&& 511 = Enter.ord (idx limit) := by rw [bits,masked]
  have page : ((Slot.va a 0 >>> 6) <<< 12) + s.regs.get 22 = direct a := by
    rw [bias,Clear.address aligned]
  apply Instruction.link (ops := rv_ops% index) (by kernel_rfl)
  erw [Segment.shr (Slot.va a 0 >>> 6) (by exact congrArg (fun x : PAddr => x >>> 6) desc),
    andi (Enter.ord (idx limit)) (by exact mask),Segment.shl ((Slot.va a 0 >>> 6) <<< 12),
    Segment.add (direct a) (by exact page),
    Segment.shl (Enter.offset (idx limit)) (by exact AllocEntry.Install.shift _),
    Segment.add (wordAt (direct a) (idx limit))]
  rfl

theorem inspectRun (s : State) (f : Bytes) (region : Memset.Region bank a 4096)
    (desc : s.regs.get 10 = Slot.va a 0) (bits : s.regs.get 11 = shifted limit)
    (bias : s.regs.get 22 = Clear.delta) (aligned : a.toNat % 4096 = 0)
    (flag : Enter.selected f (idx limit) &&& 1 = flagValue limit) :
    Early.run indexPC (Memset.lend s a 4096 f) inspect bank =
      some (exitPC limit,Memset.lend (tested (indexed s a limit)
        (Enter.selected f (idx limit)) limit) a 4096 f) := by
  have locate := indexRun (s := Memset.lend s a 4096 f) (bank := bank)
    (a := a) (limit := limit) desc bits bias aligned
  have hi : idx limit < 512 := by unfold idx; split <;> decide
  let pte := Enter.selected f (idx limit)
  have read : Early.run loadPC (indexed (Memset.lend s a 4096 f) a limit) load bank =
      some (testPC,Memset.lend ((indexed s a limit).set 10 pte) a 4096 f) := by
    apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
    erw [Segment.deref (Enter.loaded region hi s.mem f)]
    rfl
  have taken : bcond .BNE (flagValue limit) 0 = wide limit := by
    unfold flagValue; cases wide limit <;> decide
  refine Early.run_chain (Early.run_chain locate read) ?_
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [andi (flagValue limit) (by exact flag),PadIntegral.branch (dest := presentPC) (wide limit)
    (by decide +kernel) (by exact taken) (by kernel_rfl)]
  unfold exitPC
  split <;> rfl

theorem post (s : State) (a limit pte : PAddr) (d : Nat) :
    Post s (tested (indexed (located s a limit d) a limit) pte limit) limit := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d⟩ := hk
  simp only [tested,indexed,located,exposed,selectedState,State.set,RegMap.get,RegMap.set,
    ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]

end M0.Runtime.Kspace.Table.DirectMap.Check
