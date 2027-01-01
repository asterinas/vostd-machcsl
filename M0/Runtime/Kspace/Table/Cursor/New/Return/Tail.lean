import M0.Runtime.Kspace.Table.Cursor.New.Return.Copy

/-! The caller's token and the call-site address are followed by
the start, current address and end of the requested range. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {r q : RegMap} {d : Nat} {source lo hi rank : PAddr} {m n : Memory}

def delivered (s : State) (d : Nat) (source lo hi : PAddr) : State :=
  ⟨(tagged s d).regs.set 10 source,install s.mem (words s.regs d source lo hi)⟩

def marked (s : State) (d : Nat) (source lo hi rank : PAddr) : State :=
  let t := delivered s d source lo hi
  let v := rank.setWidth 8
  ⟨t.regs,put (physical (output d + 105)) 1 v (put (physical (output d + 104)) 1 v t.mem)⟩

theorem locationRun (h : ReadyAt s r d source lo hi rank) :
    Early.run locationPC (tagged s d) location imageBank =
      some (bytesPC,delivered s d source lo hi) := by
  have lastSlots := tailSlots h
  unfold last at lastSlots
  have loc := lastSlots.tail
  have a := loc (output d + 72) List.mem_cons_self
  have b := loc.tail (output d + 80) List.mem_cons_self
  have c := loc.tail.tail (output d + 88) List.mem_cons_self
  have e := loc.tail.tail.tail (output d + 96) List.mem_cons_self
  apply Instruction.link (ops := rv_ops% location) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) (x := source) (locationWord h)
      (by exact congrArg (· + 56) h.stack),
    Segment.store (op := .sd) (va := output d + 72) a.1 a.2 source
      (by exact congrArg (· + 72) h.dest),
    Segment.store (op := .sd) (va := output d + 80) b.1 b.2 lo
      (by exact congrArg (· + 80) h.dest) (by exact h.start),
    Segment.store (op := .sd) (va := output d + 88) c.1 c.2 lo
      (by exact congrArg (· + 88) h.dest) (by exact h.start),
    Segment.store (op := .sd) (va := output d + 96) e.1 e.2 hi
      (by exact congrArg (· + 96) h.dest) (by exact h.stop)]
  rw [delivered,words,install_append]
  rfl

theorem bytesReady (h : ReadyAt s r d source lo hi rank) (i : Nat) (ok : i ≤ 105) :
    Has (delivered s d source lo hi).mem (physical (output d + BitVec.ofNat 64 i)) 1 :=
  (footprint h.layout s.mem s.regs source lo hi).has
    (Segment.narrow (h.space (short h.layout i ok).2.1) (by decide))

theorem levelsRun (h : ReadyAt s r d source lo hi rank) :
    Early.run bytesPC (delivered s d source lo hi) levels imageBank =
      some (restorePC,marked s d source lo hi rank) := by
  let v := rank.setWidth 8
  have value : Store.sb.value (s.regs.get 8) = v := by rw [h.level]; rfl
  have first := Writes.store (delivered s d source lo hi).mem (physical (output d + 104)) 1 v
  apply Instruction.link (ops := rv_ops% levels) (by kernel_rfl)
  erw [Segment.store (op := .sb) (va := output d + 104) (short h.layout 104 (by decide)).1
      (bytesReady h 104 (by decide)) v (by exact congrArg (· + 104) h.dest) (by exact value),
    Segment.store (op := .sb) (va := output d + 105) (short h.layout 105 (by decide)).1
      (first.has (bytesReady h 105 (by decide))) v
      (by exact congrArg (· + 105) h.dest) (by exact value)]
  rfl

end M0.Runtime.Kspace.Table.Cursor.New.Return
