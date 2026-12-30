import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Fields
import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Unpack

/-! Store the representation at sp + 8 and pass its address to
the leaf encoder. The level is the second, register argument. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old pa : PAddr}
    {d k : Nat} {n : BitVec 16}

open Setup (sp localPA)

def saved (s : State) (d : Nat) (pa : PAddr := 0) : State := ⟨s.regs.set 10 2,paged s.mem d pa⟩
def written (s : State) (d : Nat) (pa : PAddr := 0) : State := ⟨s.regs.set 10 2,packed s.mem d pa⟩

def called (s : State) (d : Nat) : State :=
  ((s.set 10 (sp d + 8)).set 1 (PcRel.upper callPC exitPC)).set 1 returnPC

def result (s : State) (d : Nat) (limit : PAddr) (pa : PAddr := 0) :=
  called (written (current s d limit pa) d pa) d

theorem pageRun (layout : Setup.Layout d) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = sp d) (addr : s.regs.get 10 = pa) :
    Early.run pagePC s page imageBank = some (packPC,saved s d pa) := by
  have slot := layout.localRoom.slot 16
  apply Instruction.link (ops := rv_ops% page) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := sp d + 16) slot.1.1 (space slot.1.2)
      pa (by exact congrArg (· + 16) stack) (by exact addr),
    PadIntegral.literal 2]
  rfl

theorem packRun (layout : Setup.Layout d) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = sp d) (low : s.regs.get 14 = 4)
    (high : s.regs.get 13 = 3) (kind : s.regs.get 12 = 2) (pa : PAddr := 0) :
    Early.run packPC (saved s d pa) pack imageBank = some (argPC,written s d pa) := by
  have set := Writes.store s.mem (localPA d 16) 8 pa
  have free : Walk.StackSpace (paged s.mem d pa) := fun ok => set.has (space ok)
  have a := Invoke.single layout.localRoom free 8
  have b := Invoke.single layout.localRoom free 9
  have c := Invoke.single layout.localRoom free 10
  have e := Invoke.single layout.localRoom free 11
  have r := Writes.store (paged s.mem d pa) (localPA d 8) 1 2
  have t := Writes.store (tagged s.mem d pa) (localPA d 9) 1 4
  have u := Writes.store (flagged s.mem d pa) (localPA d 10) 1 3
  have x : Store.sb.value (s.regs.get 14) = 4 := by rw [low]; rfl
  have y : Store.sb.value (s.regs.get 13) = 3 := by rw [high]; rfl
  have z : Store.sb.value (s.regs.get 12) = 2 := by rw [kind]; rfl
  apply Instruction.link (ops := rv_ops% pack) (by kernel_rfl)
  erw [Segment.store (op := .sb) (va := sp d + 8) a.ok a.space 2
      (by exact congrArg (· + 8) stack) (by kernel_rfl),
    Segment.store (op := .sb) (va := sp d + 9) b.ok (r.has b.space) 4
      (by exact congrArg (· + 9) stack) (by exact x),
    Segment.store (op := .sb) (va := sp d + 10) c.ok (t.has (r.has c.space)) 3
      (by exact congrArg (· + 10) stack) (by exact y),
    Segment.store (op := .sb) (va := sp d + 11) e.ok (u.has (t.has (r.has e.space))) 2
      (by exact congrArg (· + 11) stack) (by exact z)]
  rfl

theorem callRun (stack : s.regs.get 2 = sp d) :
    Early.run argPC s call imageBank = some (exitPC,called s d) := by
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [Steps.addi (sp d + 8) (by exact congrArg (· + 8) stack),
    PadIntegral.core 1 (PcRel.upper callPC exitPC)]
  kernel_rfl

theorem readyScratch (h : Ready s d limit pa) : Walk.StackSpace (scratch s.mem d limit) :=
  fun ok => (scratchWrites h.layout s.mem limit).has (h.space ok)

theorem finishRun (h : Ready s d limit pa) :
    Early.run pagePC (current s d limit pa) finish imageBank = some (exitPC,result s d limit pa) := by
  have page := pageRun (s := current s d limit pa) h.layout (readyScratch h) h.stack (show _ = pa from rfl)
  have flags := packRun (s := current s d limit pa) h.layout (readyScratch h) h.stack rfl rfl rfl pa
  have jump := callRun (s := written (current s d limit pa) d pa) (d := d) h.stack
  exact Early.run_chain (Early.run_chain page flags) jump

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
