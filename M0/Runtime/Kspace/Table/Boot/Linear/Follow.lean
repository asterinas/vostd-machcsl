import M0.Runtime.Kspace.Table.Boot.Linear.Return
import M0.Runtime.Kspace.Table.Boot.Linear.Attach

/-! Both exits retain the actual pages from the linear mapping loop.
The aligned branch returns after releasing its guard. A partial tail
installs a locked, zeroed child using the surviving CPU-local pages. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

variable {b : BootConfig} {s t u : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def nextPC (b : BootConfig) :=
  if b.limit.toNat % 2^30 = 0 then Drop.returnPC else Vacancy.resumePC

def followRows := (cacheRows ++ attachRows) ++ releaseRows
def allRows := rows ++ followRows

structure Advanced (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ u, Reached img b s u r a x word ∧
    if b.limit.toNat % 2^30 = 0 then Returned b u t a word
    else Attached img b s u t r a word

theorem Advanced.aligned (h : Advanced img b s t r a x word)
    (zero : b.limit.toNat % 2^30 = 0) :
    nextPC b = Drop.returnPC ∧ Released b t a word := by
  obtain ⟨_,_,after⟩ := h.trace
  rw [ite_eq_left zero] at after
  exact ⟨ite_eq_left zero,after.toReleased⟩

theorem Advanced.partialPage (h : Advanced img b s t r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    nextPC b = Vacancy.resumePC ∧ ∃ u, Reached img b s u r a x word ∧
      Attached img b s u t r a word := by
  obtain ⟨u,entry,after⟩ := h.trace
  rw [ite_eq_right rest] at after
  exact ⟨ite_eq_right rest,u,entry,after⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
def finalPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  if b.limit.toNat % 2^30 = 0 then pages b real r a word else expandedPages b real r a word

include hc image p cov ram

theorem follow (elf : Next.ImageOK img) (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundary b)
      iprop(t.own cpu ∗ pages b real r a word) followRows (nextPC b)
      iprop(∃ z : State, ⌜Advanced img b s z r a x word⌝ ∗ z.own cpu ∗ finalPages b real r a word) := by
  unfold boundary nextPC finalPages
  by_cases zero : b.limit.toNat % 2^30 = 0
  · simp only [ite_eq_left zero]
    obtain ⟨z,path,post⟩ := toReturn (rsw := rsw) (real := real) cpu hc image p cov ram h small zero
    apply Replay.Program.embedTransition _ (fun _ hit => List.mem_append_right (cacheRows ++ attachRows) hit)
    apply path.consequence .rfl
    iintro H
    iexists z
    iframe H
    ipureintro
    exact ⟨t,h,by rw [ite_eq_left zero]; exact post⟩
  simp only [ite_eq_right zero]
  obtain ⟨v,call,cache⟩ := toCache (rsw := rsw) (real := real) cpu hc image p cov ram elf h small zero
  have path := attach (real := real) (rsw := rsw) cpu hc image p cov ram h small cache
  apply Replay.Program.embedTransition _ (fun _ hit => List.mem_append_left releaseRows hit)
  apply (call.append path).consequence .rfl
  iintro ⟨%z,%post,H⟩
  iexists z
  iframe H
  ipureintro
  exact ⟨t,h,by rw [ite_eq_right zero]; exact post⟩

theorem advance (elf : Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : PTE.Encode.ISA s.mem word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) allRows (nextPC b)
      iprop(∃ t : State, ⌜Advanced img b s t r a x word⌝ ∗ t.own cpu ∗ finalPages b real r a word) := by
  have path := reach (rsw := rsw) (real := real) cpu hc image p cov ram h small isa
  exact path.bind (own := fun v : State => iprop(v.own cpu ∗ pages b real r a word))
    (fun _ out => follow cpu hc image p cov ram elf out small)

end M0.Runtime.Kspace.Table.Boot.Linear
