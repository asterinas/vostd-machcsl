import M0.Runtime.Kspace.Table.DirectMap.Next.Spec

/-! SP-relative writes publish both endpoints, including the wrapped
endpoint when the selector is about to use its shortest fallback. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (core literal)
open Cursor (lo hi)
open Report (Word)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {s : State} {d : Nat} {start : PAddr}

def forward (a n : PAddr) : PAddr := if a.ult (a+n) then 1 else 0

theorem mask (a n : PAddr) : (0 - forward a n) &&& n = covered a n := by
  unfold forward covered
  split
  · change BitVec.allOnes 64 &&& n = n
    exact BitVec.allOnes_and
  change 0#64 &&& n = 0
  exact BitVec.zero_and

def endpoints (r : RegMap) (start : PAddr) :=
  let len := length r
  let a := base start
  let r := ((r.set 10 (PcRel.upper entry KA.minPaddr)).set 10 start).set 10 (start >>> 12)
  let r := ((r.set 11 (-1)).set 10 ((start >>> 12) <<< 6)).set 11 Setup.metaBase
  ((r.set 19 a).set 20 len).set 11 (a+len)

def compared (r : RegMap) (a len : PAddr) :=
  let r := (r.set 10 (forward a len)).set 10 (0 - forward a len)
  (r.set 10 (covered a len)).set 12 (covered a len >>> 39)

def computed (r : RegMap) (start : PAddr) :=
  compared (endpoints r start) (base start) (length r)

def prepared (s : State) (d : Nat) (start : PAddr) : State :=
  ⟨computed s.regs start,put (hi d) 8 (base start + length s.regs)
    (put (lo d) 8 (base start) s.mem)⟩

private def comparePC := rv_pc% KA.initKernelTable [191]
private def storePC := rv_pc% KA.initKernelTable [195]
private def firstPart := rv_sites% snapshot [entry,comparePC]
private def secondPart := rv_sites% snapshot [comparePC,storePC]
private def thirdPart := rv_sites% snapshot [storePC,sizePC]

private theorem loadRun (h : Ready s d start) :
    Early.run entry s firstPart imageBank = some (comparePC,⟨endpoints s.regs start,s.mem⟩) := by
  have minWord : PadIntegral.Read imageBank s.mem KA.minPaddr 8 start :=
    ⟨by decide +kernel,h.first⟩
  have addr : PcRel.upper entry KA.minPaddr + (PcRel.lo12 entry KA.minPaddr).signExtend 64 =
      KA.minPaddr := by decide +kernel
  let a := base start
  let len := length s.regs
  apply Instruction.link (ops := rv_ops% firstPart) (by kernel_rfl)
  erw [core 10 (PcRel.upper entry KA.minPaddr)]
  erw [PadIntegral.load (op := .ld) (x := start) minWord (by exact addr)]
  erw [Segment.shr (start >>> 12),literal (-1),Segment.shl ((start >>> 12) <<< 6)]
  erw [Segment.shl Setup.metaBase (by exact (show (-1:PAddr) <<< 45 = Setup.metaBase by decide)),Segment.add a]
  erw [Steps.sub len,Segment.add (a+len)]
  rfl

private theorem compareRun (r : RegMap) (m : Memory) (a len : PAddr)
    (first : r.get 19 = a) (last : r.get 11 = a + len) (size : r.get 20 = len) :
    Early.run comparePC ⟨r,m⟩ secondPart imageBank =
      some (storePC,⟨compared r a len,m⟩) := by
  apply Instruction.link (ops := rv_ops% secondPart) (by kernel_rfl)
  erw [Steps.alu (forward a len) (by
      change (if (r.get 19).ult (r.get 11) then (1 : PAddr) else 0) = _
      rw [first,last]; rfl),
    Steps.sub (0 - forward a len),Segment.mask (covered a len)
      (by change (0 - forward a len) &&& r.get 20 = _; rw [size,mask]),
    Segment.shr (covered a len >>> 39)]
  rfl

private theorem storeRun (h : Ready s d start) :
    Early.run storePC ⟨computed s.regs start,s.mem⟩ thirdPart imageBank =
      some (sizePC,prepared s d start) := by
  have first := h.room.slot 32
  have last := h.room.slot 40
  have write := Writes.store s.mem (lo d) 8 (base start)
  apply Instruction.link (ops := rv_ops% thirdPart) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := Stack.addr d + 32) first.1.1
      (h.space first.1.2) (base start) (by exact congrArg (· + 32) h.stack),
    Segment.store (op := .sd) (va := Stack.addr d + 40) last.1.1
      (write.has (h.space last.1.2)) (base start + length s.regs)
      (by exact congrArg (· + 40) h.stack)]
  rfl

theorem prepareRun (h : Ready s d start) :
    Early.run entry s prepare imageBank = some (sizePC,prepared s d start) := by
  rw [show prepare = firstPart ++ secondPart ++ thirdPart by kernel_rfl]
  have middle := compareRun (endpoints s.regs start) s.mem (base start) (length s.regs) rfl rfl rfl
  exact Early.run_chain (Early.run_chain (loadRun h) middle) (storeRun h)

theorem preparedWords (h : Ready s d start) :
    let m := (prepared s d start).mem
    Word m (lo d) 8 (base start) ∧ Word m (hi d) 8 (base start + length s.regs) ∧
      Writes s.mem m (lo d) 16 := by
  have write := Writes.store s.mem (lo d) 8 (base start)
  have done := Writes.store (put (lo d) 8 (base start) s.mem) (hi d) 8 (base start + length s.regs)
  have first : Has s.mem (lo d) 8 := h.space (h.room.slot 32).1.2
  have last : Has s.mem (hi d) 8 := h.space (h.room.slot 40).1.2
  have pos := h.room.geometry.2.1
  exact ⟨done.keep (same first _) (.inr (by omega)),same (write.has last) _,
    (write.widen (Nat.le_refl _) (by omega)).trans (done.widen (by omega) (by omega))⟩

end M0.Runtime.Kspace.Table.DirectMap.Next
