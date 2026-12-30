import M0.Runtime.Kspace.Table.Boot.Linear.WriteBase
import M0.Runtime.Kspace.Table.Boot.Linear.WriteMedium
import M0.Runtime.Kspace.Table.DirectMap.Resume.Link

/-! Resume the allocation callback on the same cursor. Both continuations
read the first PTE of the fresh page, but only a base-page request needs
another table. The earlier inspection and descent sites are reused. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
open DirectMap

variable {b : BootConfig} {s t u v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def partialRows := (cacheRows ++ attachRows) ++ (DirectMap.Resume.rows ++ rows)

theorem baseWriteIncluded : baseWriteRows ⊆ partialRows := by
  intro row hit
  have step (old : row ∈ rows) : row ∈ partialRows :=
    List.mem_append_right _ (List.mem_append_right _ old)
  simp only [baseWriteRows,baseStoreRows,afterSecondRows,List.mem_append] at hit
  rcases hit with (((down|alloc)|store)|(((resume|check)|call)|write))
  · have used := deeperIncluded down
    simp only [partialRows,cacheRows,allocateRows,List.mem_append,used,true_or]
  · exact List.mem_append_left _ (secondIncluded alloc)
  · exact List.mem_append_left _ (List.mem_append_right _ (reattachIncluded store))
  · exact List.mem_append_right _ (List.mem_append_left _ resume)
  · exact step (mediumIncluded check)
  · exact step (leafRowsIncluded call)
  · exact step (insertIncluded write)

structure Resumed (img : Image) (b : BootConfig) (s u w : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ t z, Attached img b s u t r a word ∧
    DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third ∧
      if 2^21 ≤ b.limit.toNat % 2^30 then MediumWritten b z w (newPage b r a) word
      else BaseWritten img b z w r a word

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem resume (elf : Kspace.Next.ImageOK img) (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) (h : Attached img b s u t r a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Vacancy.resumePC
      iprop(t.own cpu ∗ expandedPages b real r a word) (DirectMap.Resume.rows ++ partialRows) PTE.Write.exitPC
      iprop(∃ w : State, ⌜Resumed img b s u w r a word⌝ ∗ w.own cpu ∗ tailPages b real r a word) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨z,path,post⟩ := DirectMap.Resume.run cpu hc image access (h.resume p cov entry small rest)
    (by constructor <;> decide +kernel)
  refine (path.frame (expandedPages b real r a word)).append ?_
  by_cases enough : 2^21 ≤ b.limit.toNat % 2^30
  · have large : tailPage b = .large .second := ite_eq_left enough
    have pc : DirectMap.Resume.exitPC .third (tailPage b).tag = Check.entry := by rw [large]; rfl
    rw [pc,tailPages,ite_eq_left enough]
    have call := writeMedium (rsw := rsw) (real := real) cpu hc image p cov ram h entry
      small rest large post
    apply Replay.Program.embedTransition _ (xs := mediumWriteRows)
      (fun _ hit => List.mem_append_right _ (List.mem_append_right _ (mediumWriteIncluded hit)))
    apply call.consequence .rfl
    iintro ⟨%w,%after,H⟩
    iexists w
    iframe H
    ipureintro
    exact ⟨t,z,h,post,by rw [ite_eq_left enough]; exact after⟩
  have base : tailPage b = .base := ite_eq_right enough
  have pc : DirectMap.Resume.exitPC .third (tailPage b).tag = Down.comparePC := by rw [base]; rfl
  rw [pc,tailPages,ite_eq_right enough]
  have call := writeBase (rsw := rsw) (real := real) cpu hc image p cov ram elf h entry
    small rest base post
  apply Replay.Program.embedTransition _ (xs := baseWriteRows) (fun _ hit => baseWriteIncluded hit)
  apply call.consequence .rfl
  iintro ⟨%w,%after,H⟩
  iexists w
  iframe H
  ipureintro
  exact ⟨t,z,h,post,by rw [ite_eq_right enough]; exact after⟩

theorem toPartial (elf : Kspace.Next.ImageOK img) (h : Reached img b s t r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Enter.anotherPC
      iprop(t.own cpu ∗ pages b real r a word) partialRows PTE.Write.exitPC
      iprop(∃ w : State, ⌜Resumed img b s t w r a word⌝ ∗ w.own cpu ∗ tailPages b real r a word) := by
  obtain ⟨v,call,cache⟩ := toCache (rsw := rsw) (real := real) cpu hc image p cov ram elf h small rest
  have path := attach (real := real) (rsw := rsw) cpu hc image p cov ram h small cache
  have included : (cacheRows ++ attachRows) ++ (DirectMap.Resume.rows ++ partialRows) ⊆ partialRows := by
    intro row hit
    simp only [partialRows,List.mem_append] at hit ⊢
    grind only
  apply Replay.Program.embedTransition _ (fun _ hit => included hit)
  exact (call.append path).bind (own := fun z : State => iprop(z.own cpu ∗ expandedPages b real r a word))
    (fun _ out => resume cpu hc image p cov ram elf h small rest out)

end M0.Runtime.Kspace.Table.Boot.Linear
