import M0.Runtime.Kspace.Table.Largest.Next.Spec

/-! Pull a nonempty tuple out of largest_pages and enter the shared
selection loop. Registers s1 and s2 hold bytes left and the next VA. -/
namespace M0.Runtime.Kspace.Table.Largest.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n : PAddr} {d o : Nat}

open PadIntegral (branch literal)

variable {site : Site} {c : Mapper}

def loadedAt (site : Site) (s : State) (pa va n : PAddr) :=
  let t := ((s.set 9 n).set 18 va).set 10 pa
  (((t.set 19 4096).set 20 ((Mapper.attributes site.mapper).setWidth 64)).set 21 2).set 22 1

theorem initialAt (h : ReadyAt site s d pa va n) :
    Early.run (entryAt site) s (startAt site) imageBank =
      some (Mapper.choosePC site.mapper,loadedAt site s pa va n) := by
  have pos : 4096 ≤ n.toNat := (Page.fits_iff.mp h.fit).1
  have nz : n ≠ 0 := by intro eq; rw [eq] at pos; contradiction
  have cond : bcond .BEQ n 0 = false := by simp [bcond]; exact nz
  let off := BitVec.ofNat 64 site.offset
  have first : s.regs.get 2 + off = Stack.addr (d+site.offset) :=
    (congrArg (· + off) h.stack).trans (Stack.plus d site.offset)
  have word (n : PAddr) : s.regs.get 2 + (off + n) = Stack.addr (d+site.offset) + n := by
    rw [← BitVec.add_assoc,first]
  let endPC := Loop.finishedPCAt site.mapper
  let flags := (Mapper.attributes site.mapper).setWidth 64
  let select := Mapper.choosePC site.mapper
  cases site
  case' descriptors => apply Instruction.link (ops := rv_ops% (startAt .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (startAt .kernel)) (by kernel_rfl)
  all_goals
    erw [PadIntegral.load (op := .ld) h.iter.left (by exact first),
      branch (dest := endPC) false (by unfold endPC; decide +kernel) (by exact cond)
        (by unfold endPC; kernel_rfl),
      PadIntegral.load (op := .ld) h.iter.virtualAt (by exact word 8),
      PadIntegral.load (op := .ld) h.iter.physicalAt (by exact word 16),
      PadIntegral.core 19 4096,literal flags,literal 2,literal 1,Steps.jump select (by unfold select; kernel_rfl) (by unfold select; decide +kernel)]
    rfl

theorem prepareAt (h : ReadyAt site s d pa va n) :
    Choose.ReadyAt site.mapper (loadedAt site s pa va n) d pa va n := by
  cases site <;> exact ⟨h.room,h.space,h.stack,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev loaded := loadedAt .descriptors

theorem initial (h : Ready s d pa va n) :
    Early.run entry s start imageBank =
      some (Mapper.choosePC .descriptors,loaded s pa va n) :=
  initialAt h

theorem prepare (h : Ready s d pa va n) :
    Choose.ReadyAt .descriptors (loaded s pa va n) d pa va n :=
  prepareAt h

theorem PostAt.edits (h : PostAt c s t d pa va n) :
    Writes s.mem t.mem (physical (Stack.addr d + 208)) 16 := by
  obtain ⟨_,_,out,same,_⟩ := h.trace
  rw [← same]
  exact out.writes

theorem PostAt.progress (h : PostAt c s t d pa va n) (fit : Page.base.Fits pa va n)
    (physicalBound : pa.toNat + n.toNat < 2^64)
    (virtualBound : va.toNat + n.toNat < 2^64) :
    let l := largest pa va n
    (t.regs.get (Mapper.len c)).toNat + l.width = n.toNat ∧ (t.regs.get (Mapper.len c)).toNat < n.toNat ∧
    (t.regs.get (Mapper.virt c)).toNat = va.toNat + l.width ∧ (t.regs.get (Mapper.ahead c)).toNat = pa.toNat + l.width := by
  have width := (Page.fits_iff.mp (largest_fits fit)).1
  have pos : 0 < (largest pa va n).width := by
    cases largest pa va n with
    | base => decide +kernel
    | large k => cases k <;> decide +kernel
  obtain ⟨_,_,out,_⟩ := h.trace
  obtain ⟨remaining,target,following⟩ := out.exactSizeAt width (by omega) (by omega)
  have rest : (t.regs.get (Mapper.len c)).toNat + (largest pa va n).width = n.toNat := remaining
  exact ⟨rest,by omega,target,following⟩

end M0.Runtime.Kspace.Table.Largest.Next
