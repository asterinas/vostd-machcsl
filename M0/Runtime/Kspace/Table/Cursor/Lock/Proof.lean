import M0.Runtime.Kspace.Table.Cursor.Lock.Read
import M0.Runtime.Kspace.Table.Cursor.Lock.Prepare

/-! Reassemble the lock word and the saved cursor frame after
dispatch. The only additional store saves the locked descriptor. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (Read)

variable {b : BootConfig} {s t u v : State} {a root limit first : PAddr}
    {d : Nat} {x y : BitVec 32} {m n : Memory}

variable {source lo hi baseVA : PAddr}

theorem prepared
    (stack : t.regs.get 2 = New.sp d)
    (start : t.regs.get 19 = lo)
    (saved : Read imageBank t.mem (New.sp d + 128) 8 (Slot.va a 0))
    (level : t.regs.get 8 = Cursor.level limit)
    (descr : t.regs.get 22 = Slot.va a 0)
    (gp : t.regs.get 3 = s.regs.get 3)
    (lock : Word t.mem (field b a) 4 (x ^^^ 1))
    (edits : ∃ m, Writes s.mem m (field b a) 4 ∧
      Writes m t.mem (physical (New.sp d + 128)) 8)
    (locals : New.FrameArgs t.mem d source hi)
    (space : Walk.StackSpace t.mem) : PostAt b s (result t limit d source lo hi baseVA) a limit x d source lo hi baseVA := by
  refine ⟨⟨stack,rfl,rfl,rfl,rfl,rfl,rfl,rfl,saved⟩,level,rfl,start,descr,gp,
    lock,edits,locals,space⟩

variable (p : Plan b) (h : ReadyAt b s a limit x d source lo hi) (out : Acquired b s t a x d source)
include h out

theorem ptr : (identified t a limit d).regs.get 2 = New.sp d :=
  (out.keeps 2 (by decide)).trans h.stack

theorem beginAt : (identified t a limit d).regs.get 19 = lo :=
  (out.keeps 19 (by decide)).trans h.start

include p

theorem locals : New.FrameArgs (identified t a limit d).mem d source hi :=
  keepLocals h p out.writes (writes t a limit d)

theorem post : PostAt b s (result (identified t a limit d) limit d source lo hi baseVA) a limit x d source lo hi baseVA := by
  have stored := writes t a limit d
  have slot := h.layout.slot 128
  have stamp := out.writes
  have shape : Shape s.mem (identified t a limit d).mem := stamp.toShape.trans stored.toShape
  have save : Read imageBank (identified t a limit d).mem (New.sp d + 128) 8 (Slot.va a 0) :=
    ⟨slot.1.1,same (stamp.has (h.space slot.1.2)) (Slot.va a 0)⟩
  exact prepared (t := identified t a limit d) (ptr h out) (beginAt h out) save rfl rfl
    (out.keeps 3 (by decide))
    (stored.keep out.word (.inl (Nat.le_trans h.saved (high p h.frame))))
    ⟨_,stamp,stored⟩ (locals p h out) (fun ok => shape.has (h.space ok))

end M0.Runtime.Kspace.Table.Cursor.Lock
