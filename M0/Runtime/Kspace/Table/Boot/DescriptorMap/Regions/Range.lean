import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Cursor

/-! Read the kernel row before overwriting the iterator register.
The same unsigned mask as the descriptor cursor handles wraparound. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

open DirectMap.Next (forward mask covered order)
variable {d : Nat} {pa len offset bytes : PAddr}

open PadIntegral (core)

private def endpoints (r : RegMap) (pa len offset : PAddr) :=
  let r := (r.set 11 (PcRel.upper foundPC KA.loadedOffset)).set 18 offset
  let r := ((r.set 9 pa).set 10 len).set 18 (offset + pa)
  r.set 11 (offset + pa + len)

private def computed (r : RegMap) (pa len offset : PAddr) :=
  let a := offset + pa
  let r := endpoints r pa len offset
  let r := (r.set 12 (forward a len)).set 12 (0 - forward a len)
  (r.set 19 (covered a len)).set 10 (covered a len >>> 39)

def prepared (s : State) (d : Nat) (pa len offset : PAddr) : State :=
  ⟨computed s.regs pa len offset,put (Cursor.hi d) 8 (offset + pa + len)
    (put (Cursor.lo d) 8 (offset + pa) s.mem)⟩

private theorem fetchRun (h : Request s d i pa len offset) :
    Early.run foundPC s fetch imageBank =
      some (calcPC,⟨endpoints s.regs pa len offset,s.mem⟩) := by
  have addr : PcRel.upper foundPC KA.loadedOffset +
      (PcRel.lo12 foundPC KA.loadedOffset).signExtend 64 = KA.loadedOffset := by decide +kernel
  have first : s.regs.get 10 + (-16) = Mark.cursor i := by
    rw [h.tag,ptr,BitVec.add_assoc,show (16 : PAddr) + (-16) = 0#64 by rfl,BitVec.add_zero]
  have last : s.regs.get 10 + (-8) = Mark.cursor i + 8 := by
    rw [h.tag,ptr,BitVec.add_assoc]; rfl
  apply Instruction.link (ops := rv_ops% fetch) (by kernel_rfl)
  erw [core 11 (PcRel.upper foundPC KA.loadedOffset),
    PadIntegral.load (op := .ld) (x := offset) h.row.loaded (by exact addr),
    PadIntegral.load (op := .ld) (x := pa) h.row.start (by exact first),
    PadIntegral.load (op := .ld) (x := len) h.row.size (by exact last),
    Segment.add (offset + pa),Segment.add (offset + pa + len)]
  rfl

private theorem compareRun (s : State) (pa len offset : PAddr) :
    Early.run calcPC ⟨endpoints s.regs pa len offset,s.mem⟩ compareSpan imageBank =
      some (storePC,⟨computed s.regs pa len offset,s.mem⟩) := by
  let a := offset + pa
  apply Instruction.link (ops := rv_ops% compareSpan) (by kernel_rfl)
  erw [Steps.alu (forward a len),Steps.sub (0 - forward a len),
    Segment.mask (covered a len) (by exact mask a len),Segment.shr (covered a len >>> 39)]
  rfl

private theorem storeRun (h : Request s d i pa len offset) :
    Early.run storePC ⟨computed s.regs pa len offset,s.mem⟩ store imageBank =
      some (sizePC,prepared s d pa len offset) := by
  have first := h.room.slot 32
  have last := h.room.slot 40
  have write := Writes.store s.mem (Cursor.lo d) 8 (offset + pa)
  apply Instruction.link (ops := rv_ops% store) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := Stack.addr d + 32) first.1.1
      (h.space first.1.2) (offset + pa) (by exact congrArg (· + 32) h.stack),
    Segment.store (op := .sd) (va := Stack.addr d + 40) last.1.1
      (write.has (h.space last.1.2)) (offset + pa + len) (by exact congrArg (· + 40) h.stack)]
  rfl

theorem prepareRun (h : Request s d i pa len offset) :
    Early.run foundPC s prepare imageBank = some (sizePC,prepared s d pa len offset) :=
  Early.run_chain (Early.run_chain (fetchRun h) (compareRun s pa len offset)) (storeRun h)

theorem preparedWords (h : Request s d i pa len offset) :
    let m := (prepared s d pa len offset).mem
    Word m (Cursor.lo d) 8 (offset + pa) ∧
      Word m (Cursor.hi d) 8 (offset + pa + len) ∧ Writes s.mem m (Cursor.lo d) 16 := by
  have write := Writes.store s.mem (Cursor.lo d) 8 (offset + pa)
  have done := Writes.store (put (Cursor.lo d) 8 (offset + pa) s.mem)
    (Cursor.hi d) 8 (offset + pa + len)
  have first : Has s.mem (Cursor.lo d) 8 := h.space (h.room.slot 32).1.2
  have last : Has s.mem (Cursor.hi d) 8 := h.space (h.room.slot 40).1.2
  have pos := h.room.geometry.2.1
  exact ⟨done.keep (same first _) (.inr (by omega)),same (write.has last) _,
    (write.widen (Nat.le_refl _) (by omega)).trans (done.widen (by omega) (by omega))⟩

theorem preparedKeeps (s : State) (d : Nat) (pa len offset : PAddr) (k : BitVec 5)
    (other : k ∉ [9,10,11,12,18,19]) : (prepared s d pa len offset).regs.get k = s.regs.get k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨a,b,c,e,f,g⟩ := other
  simp only [prepared,computed,endpoints,RegMap.get,RegMap.set,
    ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right e,ite_eq_right f,ite_eq_right g]

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
