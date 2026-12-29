import M0.Code.Advance
import M0.Runtime.Format.Inline.Spec

/-! Execute the indirect writer dispatch and the eleven loads restoring
the inner frame. The saved return address bypasses a second epilogue. -/
namespace M0.Runtime.Format.Console.Inline
open MachCSL LeanRV64D M0.Early M0.Mapped M0.FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5600000

variable {r : RegMap} {xs : Bytes} {m : Memory} {img : Image}

private def sp := Layer.sp .kspace .inner

private theorem slotWord (r : RegMap) (xs : Bytes) (j : Nat) (off : PAddr)
    (hj : j < saved.length := by decide +kernel)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (sp+off)) 8 = true := by decide +kernel)
    (pos : (physical (sp+off)).toNat - initStackPA.toNat =
      Spill.slot LogFrame.kspace.top (Layer.inner.first+j) := by decide +kernel) :
    Report.Word (Node.Cpus.memory (stack r xs) m) (physical (sp+off)) 8 (r.get saved[j]) :=
  stackWord _ (Spill.restore r xs saved Layer.inner.first j (by decide +kernel) hj) hit pos

theorem dispatch (ptr : r.get 12 = textAt) (data : Tables img)
    (ro : ReadOnly img (Node.Cpus.memory (stack r xs) m)) :
    Early.run start (frame (Layer.regs .kspace .inner r) (stack r xs) m) sites Allocation.imageBank =
      some (writerPC,frame (call r) (stack r xs) m) := by
  let q := r.set 12 textAt
  have step : Early.run start (frame (Layer.regs .kspace .inner q) (stack r xs) m) sites
      Allocation.imageBank = some (writerPC,frame (call q) (stack r xs) m) := by
    dsimp only [sites,q]
    rw [load .ld 6 9 24 (vtable+24) (rv_next% start [1]) (data.writer.word ro),
        Node.core (rv_next% start [2]) 8 byteCount,
        Node.core (rv_next% start [3]) 10 (KA.serialPort+2),
        Node.core (rv_next% start [4]) 11 textAt,
        Node.core (rv_next% start [5]) 12 byteCount,
        load .ld 1 2 104 (sp+104) (rv_next% start [6]) (slotWord r xs 0 104),
        load .ld 8 2 96 (sp+96) (rv_next% start [7]) (slotWord r xs 1 96),
        load .ld 9 2 88 (sp+88) (rv_next% start [8]) (slotWord r xs 2 88),
        load .ld 18 2 80 (sp+80) (rv_next% start [9]) (slotWord r xs 3 80),
        load .ld 19 2 72 (sp+72) (rv_next% start [10]) (slotWord r xs 4 72),
        load .ld 20 2 64 (sp+64) (rv_next% start [11]) (slotWord r xs 5 64),
        load .ld 21 2 56 (sp+56) (rv_next% start [12]) (slotWord r xs 6 56),
        load .ld 22 2 48 (sp+48) (rv_next% start [13]) (slotWord r xs 7 48),
        load .ld 23 2 40 (sp+40) (rv_next% start [14]) (slotWord r xs 8 40),
        load .ld 24 2 32 (sp+32) (rv_next% start [15]) (slotWord r xs 9 32),
        load .ld 25 2 24 (sp+24) (rv_next% start [16]) (slotWord r xs 10 24)]
    kernel_rfl
  dsimp only [q] at step
  rw [set_known _ _ _ ptr] at step
  exact step

theorem writerArgs (r : RegMap) (data : Text img) (ro : ReadOnly img m) :
    WriteStr.Args Allocation.imageBank m (call r) (0x49 :: text.tail) := by
  have first : text = 0x49 :: text.tail := by decide +kernel
  unfold Text at data
  rw [first] at data
  refine ⟨?_,?_⟩
  · rw [show (call r).get 12 = byteCount by kernel_rfl]
    decide +kernel
  · unfold WriteStr.limit
    rw [show (call r).get 11 = textAt by kernel_rfl,
      show (call r).get 12 = byteCount by kernel_rfl,BitVec.add_comm (byteCount : PAddr)]
    exact readable_of_checked data ro

theorem returned (r : RegMap) (xs : Bytes) (v : PAddr) :
    Done r xs (result r v) (stack r xs) := by
  refine ⟨⟨rfl,rfl,?_⟩,rfl,rfl,rfl,?_⟩
  · intro k hk
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> kernel_rfl
  · intro j hj
    exact Spill.outside (top := LogFrame.kspace.top) r xs saved Layer.inner.first j
      (by decide +kernel) (.inr hj)

end M0.Runtime.Format.Console.Inline
