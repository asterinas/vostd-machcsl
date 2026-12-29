import M0.Code.Advance
import M0.Runtime.Metadata.ResumeScan.Spec
import M0.Runtime.Metadata.Scan.Entry

/-! The first search put zero in the fresh flag. On a successful
return the flag is one, so s7 alone determines whether a pending
right interval must be checked before reading a new pool. -/
namespace M0.Runtime.Metadata.ResumeScan
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Scan
open FrameMeta (metaSP)
open PadIntegral (load literal branch move)

set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

def unpackOps : List Instruction :=
  let p := Scan.returnPC
  [⟨p,p+4,.load .lbu 10 2 0xe0⟩,
   ⟨p+4,p+8,.core (.simple (.branch .BNE 10 0 0x2e8))⟩,
   ⟨p+8,p+10,.core (.simple (.addi 11 0 0x1))⟩,
   ⟨p+10,p+12,.core (.simple (.add 10 0 25))⟩,
   ⟨p+12,p+14,.core (.simple (.add 13 0 26))⟩,
   ⟨p+14,p+16,.jump 0 0x1ffeaa⟩]

theorem unpackDecoded : unpack.map Site.instruction = unpackOps := by kernel_rfl

def unpacked (s : State) : State :=
  let r := ((s.regs.set 10 0).set 11 1).set 10 (s.regs.get 25)
  ⟨r.set 13 (s.regs.get 26),s.mem⟩

structure Cursor (m : Model) (k : Pool) (s : State) : Prop extends Constants s.regs where
  base : s.regs.get 26 = m.d.base
  stop : s.regs.get 25 = m.d.stop
  offset : s.regs.get 24 = k.next
  ptr : s.regs.get 14 = metaSP+56+k.next
  somePiece : (m.select k).isSome = true

structure Dispatched (m : Model) (i : Item) (s : State) : Prop extends Cursor m i.pool s where
  side : s.regs.get 23 = i.side.index
  pending : Pending m i.pool s.mem

def resumePC (i : Item) := if i.side = .left then pendingPC else freshPC

variable {s : State} {m : Model} {i : Item}

theorem unpackRun (h : Ready m i s) :
    Early.run Scan.returnPC s unpack imageBank = some (headerPC,unpacked s) := by
  apply Instruction.link unpackDecoded
  unfold unpackOps
  erw [load (op := .lbu) (x := 0) h.ok (congrArg (·+224) h.sp),
    branch (dest := (rv_next% Scan.returnPC [249])) false (by decide +kernel) (by rfl) (by kernel_rfl),
    literal 1,move (s.regs.get 25),move (s.regs.get 26),Steps.jump headerPC]
  rfl

theorem dispatched (h : Ready m i s) : dispatch (unpacked s).regs = resumePC i := by
  have nextSide : (unpacked s).regs.get 23 = i.side.index := h.side
  have flag : (unpacked s).regs.get 11 = 1 := rfl
  unfold dispatch gate pendingFlag resumePC
  rw [nextSide,flag]
  cases i.side <;> rfl

theorem selectedSome (h : (m.piece i).nonempty = true) : (m.select i.pool).isSome = true := by
  rcases i with ⟨k,side⟩
  cases side with
  | left =>
    change (m.left k).nonempty = true at h
    simp [Model.select,h]
  | right =>
    change (m.right k).nonempty = true at h
    simp [Model.select,h]
    split <;> rfl

theorem resume (h : Ready m i s) :
    ∃ t, Route (unpack ++ header) Scan.returnPC s (resumePC i) t ∧
      Progress s t ∧ Dispatched m i t := by
  have constants : Constants (unpacked s).regs :=
    ⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩
  have run := headerRun (s := unpacked s) h.inputs constants
  rw [dispatched h] at run
  exact ⟨_,(Route.exactRun (unpackRun h)).append (.exactRun run),⟨.refl ..,rfl,rfl,rfl⟩,
    ⟨indexedConstants m constants,rfl,rfl,h.offset,congrArg (metaSP+56+·) h.offset,
      selectedSome h.valid⟩,h.side,h.pending⟩

end M0.Runtime.Metadata.ResumeScan
