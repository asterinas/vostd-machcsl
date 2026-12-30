import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Scratch
import M0.Runtime.Metadata.Borrow.Segment.Stores

/-! Realize the temporary entry with one SD and four independent
byte stores. The store addresses are derived from the live SP. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {a limit guard pte idx : PAddr} {m : Memory}

def packed (s : State) (d : Nat) (limit pa : PAddr) : State :=
  ⟨s.regs,levelByte s.mem d limit pa⟩

def written (s : State) (d : Nat) (limit pa : PAddr) : State :=
  ⟨s.regs,scratch s.mem d limit pa⟩

theorem saveItemRun {pa : PAddr} (r : Layout d) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = sp d)
    (pageReg : s.regs.get 17 = pa) (levelReg : s.regs.get 16 = (first limit).tag) :
    Early.run saveItemPC s saveItem imageBank = some (saveFlagsPC,packed s d limit pa) := by
  have slot := r.localRoom.slot 8
  have field := Invoke.single r.localRoom space 16
  have firstWrite := Writes.store s.mem (localPA d 8) 8 pa
  have word : Store.sb.value (s.regs.get 16) = (first limit).level := by
    rw [levelReg,first]
    split <;> rfl
  apply Instruction.link (ops := rv_ops% saveItem) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := sp d + 8) slot.1.1 (space slot.1.2)
      pa (by exact congrArg (· + 8) stack) (by exact pageReg),
    Segment.store (op := .sb) (va := sp d + 16) field.ok (firstWrite.has field.space)
      (first limit).level (by exact congrArg (· + 16) stack) (by exact word)]
  rfl

theorem saveFlagsRun (r : Layout d) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = sp d) (lo : s.regs.get 6 = 4) (hi : s.regs.get 5 = 3)
    (kind : s.regs.get 15 = 2) (limit pa : PAddr) :
    Early.run saveFlagsPC (packed s d limit pa) saveFlags imageBank =
      some (guardPC,written s d limit pa) := by
  have firstWrite := Writes.store s.mem (localPA d 8) 8 pa
  have secondWrite := Writes.store (page s.mem d pa) (localPA d 16) 1 (first limit).level
  have ready : Walk.StackSpace (levelByte s.mem d limit pa) :=
    fun ok => secondWrite.has (firstWrite.has (space ok))
  have f := Invoke.single r.localRoom ready 17
  have g := Invoke.single r.localRoom ready 18
  have k := Invoke.single r.localRoom ready 19
  have w := Writes.store (levelByte s.mem d limit pa) (localPA d 17) 1 4
  have v := Writes.store (low s.mem d limit pa) (localPA d 18) 1 3
  have x : Store.sb.value (s.regs.get 6) = 4 := by rw [lo]; rfl
  have y : Store.sb.value (s.regs.get 5) = 3 := by rw [hi]; rfl
  have z : Store.sb.value (s.regs.get 15) = 2 := by rw [kind]; rfl
  apply Instruction.link (ops := rv_ops% saveFlags) (by kernel_rfl)
  erw [Segment.store (op := .sb) (va := sp d + 17) f.ok f.space 4
      (by exact congrArg (· + 17) stack) (by exact x),
    Segment.store (op := .sb) (va := sp d + 18) g.ok (w.has g.space) 3
      (by exact congrArg (· + 18) stack) (by exact y),
    Segment.store (op := .sb) (va := sp d + 19) k.ok (v.has (w.has k.space)) 2
      (by exact congrArg (· + 19) stack) (by exact z)]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
