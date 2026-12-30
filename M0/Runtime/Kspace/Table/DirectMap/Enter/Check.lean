import M0.Runtime.Kspace.Table.DirectMap.Enter.Bounds
import M0.Runtime.Kspace.Table.DirectMap.Enter.Frame
import M0.Runtime.Kspace.Table.DirectMap.Select
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! The zero alignment remainder stored on the callee's stack does
not overlap the request or the relocated cursor. The length test
uses the same unsigned comparison as the caller's size probe. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {a limit pa : PAddr} {l : Depth} {page : Page} {m n : Memory}

open PadIntegral (move literal core branch)

def maskedAt (s : State) (page : Page) := (s.set 13 (page.word + (-1))).set 13 0
abbrev masked (s : State) (l : Depth) := maskedAt s (.large l)

def result (s : State) (d : Nat) (limit pa : PAddr) : State :=
  let t := (s.set 12 (limit - pa)).set 11 (first limit).tag
  ⟨(t.regs.set 22 15).set 22 Clear.delta,put (physical (sp d)) 8 0 s.mem⟩

theorem maskRunAt (size : s.regs.get 11 = page.word) (start : s.regs.get 10 = direct pa)
    (aligned : (page.word + (-1)) &&& direct pa = 0) :
    Early.run maskPC s mask imageBank = some (checkPC,maskedAt s page) := by
  have ok : (page.word + (-1)) &&& s.regs.get 10 = 0 := by rw [start]; exact aligned
  apply Instruction.link (ops := rv_ops% mask) (by kernel_rfl)
  erw [Steps.addi (page.word + (-1)) (by exact congrArg (· + (-1)) size),
    Segment.mask 0 (by exact ok)]
  rfl

theorem checkRunAt (ok : Slots.valid (sp d)) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = sp d)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa))
    (cursor : s.regs.get 8 = Stack.addr d + 48)
    (room : Cursor.Room d) (fits : (limit - pa).ult page.word = false)
    (below : (physical (sp d)).toNat + 160 = initStackPA.toNat + d)
    (size : s.regs.get 11 = page.word)
    (start : s.regs.get 10 = direct pa) (stop : s.regs.get 12 = direct limit)
    (rem : s.regs.get 13 = 0) (tag : s.regs.get 21 = page.tag) :
    Early.run checkPC s check imageBank = some (target limit page,result s d limit pa) := by
  have addr : s.regs.get 2 + 0#64 = sp d := by rw [stack,BitVec.add_zero]
  have aligned : bcond .BNE (s.regs.get 13) 0 = false := by rw [rem]; rfl
  have length : s.regs.get 12 - s.regs.get 10 = limit - pa := by
    rw [start,stop]
    change (0xffff800000000000 : PAddr) + limit - (0xffff800000000000 + pa) = limit - pa
    rw [← BitVec.sub_sub,BitVec.add_comm _ limit,BitVec.add_sub_cancel]
  have long : bcond .BLTU (limit - pa) (s.regs.get 11) = false := by
    rw [size]; exact fits
  have eq : bcond .BNE (s.regs.get 21) (Load.lbu.extend (Cursor.Lock.byteLevel limit)) =
      (if page.tag = (first limit).tag then false else true) := by
    rw [tag,firstByte]
    split <;> rename_i h <;> simp [bcond,h]
  have base : (physical (Stack.addr d + 48)).toNat = initStackPA.toNat + (d+48) :=
    (room.slot 48).2
  have updated := objectKeep room obj (Writes.store s.mem (physical (sp d)) 8 0)
    (.inl (by omega))
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [Segment.store (op := .sd) ok.1 (space ok.2) 0 (by exact addr) (by exact rem),
    branch (dest := unalignedPC) false (by decide +kernel) (by exact aligned) (by kernel_rfl),
    Steps.sub (limit - pa) (by exact length),
    branch (dest := shortPC) false (by decide +kernel) (by exact long) (by kernel_rfl),
    PadIntegral.load (op := .lbu) updated.level (by exact congrArg (· + 104) cursor),
    literal 15,Segment.shl Clear.delta,
    branch (dest := anotherPC) (if page.tag = (first limit).tag then false else true)
      (by decide +kernel) (by exact eq) (by kernel_rfl)]
  rw [firstByte,target]
  split <;> rfl

theorem maskRun (size : s.regs.get 11 = l.word) (start : s.regs.get 10 = direct pa)
    (aligned : (l.word + (-1)) &&& direct pa = 0) :
    Early.run maskPC s mask imageBank = some (checkPC,masked s l) :=
  maskRunAt (page := .large l) size start aligned

theorem checkRun (ok : Slots.valid (sp d)) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = sp d)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa))
    (cursor : s.regs.get 8 = Stack.addr d + 48)
    (room : Cursor.Room d) (fits : (limit - pa).ult (first limit).word = false)
    (below : (physical (sp d)).toNat + 160 = initStackPA.toNat + d)
    (size : s.regs.get 11 = (first limit).word)
    (start : s.regs.get 10 = direct pa) (stop : s.regs.get 12 = direct limit)
    (rem : s.regs.get 13 = 0) (tag : s.regs.get 21 = (first limit).tag) :
    Early.run checkPC s check imageBank = some (exitPC,result s d limit pa) := by
  rw [← target_same limit]
  exact checkRunAt (page := .large (first limit)) ok space stack obj cursor room fits below
    size start stop rem tag

end M0.Runtime.Kspace.Table.DirectMap.Enter
