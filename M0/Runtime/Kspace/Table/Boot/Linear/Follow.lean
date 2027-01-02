import M0.Runtime.Kspace.Table.Boot.Linear.Next
import M0.Runtime.Kspace.Table.Boot.Linear.TailStep

/-! Both exits retain the actual pages from the linear mapping loop.
The aligned branch begins constructing the descriptor cursor. A partial
tail has installed a leaf, advanced the cursor and run the next loop test. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

variable {b : BootConfig} {s t u : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def nextPC (b : BootConfig) :=
  if b.limit.toNat % 2^30 = 0 then KA.cursorNew else Loop.targetPC (tailLeft b)

/-- Exclusive physical end of the contiguous prefix covered by the stores so far. -/
def mappedEnd (b : BootConfig) : Nat :=
  if b.limit.toNat % 2^30 = 0 then b.limit.toNat
  else count b * 2^30 + (tailPage b).width

theorem mappedEnd_le (valid : Cursor.Range b.limit) : mappedEnd b ≤ b.limit.toNat := by
  have := valid.aligned
  unfold mappedEnd count tailPage
  split
  · exact Nat.le_refl _
  split
  · change _ + 2^21 ≤ _
    omega
  · change _ + 4096 ≤ _
    omega

/-- The counter used by the next machine branch matches the unfilled suffix. -/
theorem Continued.bounds (h : Continued img b s u t r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    (tailEnd b).toNat = mappedEnd b ∧
    (tailLeft b).toNat = b.limit.toNat - mappedEnd b := by
  have account := h.range.account
  have bound := mappedEnd_le h.range.bounds
  rw [mappedEnd,ite_eq_right rest] at bound ⊢
  have endAt : (tailEnd b).toNat = count b * 2^30 + (tailPage b).width := by
    rw [tailEnd,BitVec.toNat_add,offset_nat (Nat.le_refl _),Page.bytes]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound b.limit.isLt)
  exact ⟨endAt,by omega⟩

def allRows := continuedRows ++ nextRows

structure Advanced (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ u, Reached img b s u r a x word ∧
    if b.limit.toNat % 2^30 = 0 then ReadyNext b u t a word
    else Continued img b s u t r a x word

theorem Advanced.aligned (h : Advanced img b s t r a x word)
    (zero : b.limit.toNat % 2^30 = 0) :
    nextPC b = KA.cursorNew ∧ ∃ u, Reached img b s u r a x word ∧ ReadyNext b u t a word := by
  obtain ⟨u,entry,after⟩ := h.trace
  rw [ite_eq_left zero] at after
  exact ⟨ite_eq_left zero,u,entry,after⟩

theorem Advanced.partialPage (h : Advanced img b s t r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    nextPC b = Loop.targetPC (tailLeft b) ∧ ∃ u, Reached img b s u r a x word ∧
      Continued img b s u t r a x word := by
  obtain ⟨u,entry,after⟩ := h.trace
  rw [ite_eq_right rest] at after
  exact ⟨ite_eq_right rest,u,entry,after⟩

/-- Decide which branch and page size the caller actually selected
from the length of the suffix after the first smaller leaf. -/
def nextSize (b : BootConfig) : Page :=
  if 2^21 ≤ b.limit.toNat - mappedEnd b then .large .second else .base

theorem Continued.size (h : Continued img b s u t r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    Loop.selected (tailEnd b) (tailLeft b) = nextSize b := by
  obtain ⟨pos,remaining⟩ := h.bounds rest
  rw [nextSize,← remaining]
  rw [mappedEnd,ite_eq_right rest,count] at pos remaining
  apply selectSmaller
  · omega
  intro enough
  have medium : 2^21 ≤ b.limit.toNat % 2^30 := by omega
  rw [tailPage,ite_eq_left medium] at pos
  change (tailEnd b).toNat = _ + 2^21 at pos
  have addr := h.range.address
  exact ⟨by omega,by omega⟩

theorem Advanced.decision (h : Advanced img b s t r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0) (more : tailLeft b ≠ 0) :
    nextPC b = KA.cursorMap ∧ t.regs.get 12 = (nextSize b).word ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 209) 1 (nextSize b).level ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 216) 8
      (BitVec.ofNat 64 (mappedEnd b)) ∧
    (t.regs.get 19).toNat + (nextSize b).width = b.limit.toNat - mappedEnd b := by
  obtain ⟨pc,_,_,out⟩ := h.partialPage rest
  obtain ⟨pos,remaining⟩ := out.bounds rest
  obtain ⟨branch,⟨_,_,sent⟩,_,balance⟩ := out.next more
  rw [out.size rest] at sent balance
  have addr : BitVec.ofNat 64 (mappedEnd b) = tailEnd b := by
    rw [← pos,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨pc.trans branch,sent.width,sent.level,?_,balance.trans remaining⟩
  rw [addr]
  exact sent.address

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
def finalPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  if b.limit.toNat % 2^30 = 0 then pages b real r a word else tailPages b real r a word

include hc image p cov ram

theorem follow (elf : Kspace.Next.ImageOK img) (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundary b)
      iprop(t.own cpu ∗ pages b real r a word) allRows (nextPC b)
      iprop(∃ z : State, ⌜Advanced img b s z r a x word⌝ ∗ z.own cpu ∗ finalPages b real r a word) := by
  unfold boundary nextPC finalPages
  by_cases zero : b.limit.toNat % 2^30 = 0
  · simp only [ite_eq_left zero]
    obtain ⟨z,path,post⟩ := toNext (rsw := rsw) (real := real) cpu hc image p cov ram h small zero
    apply Replay.Program.embedTransition _ (fun _ hit => List.mem_append_right continuedRows hit)
    apply path.consequence .rfl
    iintro H
    iexists z
    iframe H
    ipureintro
    exact ⟨t,h,by rw [ite_eq_left zero]; exact post⟩
  simp only [ite_eq_right zero]
  have path := continueTail (rsw := rsw) (real := real) cpu hc image p cov ram elf h small zero
  apply Replay.Program.embedTransition _ (fun _ hit => List.mem_append_left nextRows hit)
  apply path.consequence .rfl
  iintro ⟨%z,%post,H⟩
  iexists z
  iframe H
  ipureintro
  exact ⟨t,h,by rw [ite_eq_right zero]; exact post⟩

theorem advance (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) allRows (nextPC b)
      iprop(∃ t : State, ⌜Advanced img b s t r a x word⌝ ∗ t.own cpu ∗ finalPages b real r a word) := by
  have path := reach (rsw := rsw) (real := real) cpu hc image p cov ram h small isa
  have included : rows ++ allRows ⊆ allRows := by
    intro row hit
    rcases List.mem_append.mp hit with step | done
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ step)))
    exact done
  apply Replay.Program.embedTransition _ (fun _ hit => included hit)
  exact path.bind (own := fun v : State => iprop(v.own cpu ∗ pages b real r a word))
    (fun _ out => follow cpu hc image p cov ram elf out small)

end M0.Runtime.Kspace.Table.Boot.Linear
