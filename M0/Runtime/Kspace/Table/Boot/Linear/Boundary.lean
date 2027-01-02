import M0.Runtime.Kspace.Table.Boot.Linear.Client
import M0.Runtime.Kspace.Table.Boot.Linear.Descend

/-! At an aligned end, the tested branch reaches cursor destruction.
A partial final chunk goes back through the real entry checks, this
time with a requested page level below that of the active guard. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

variable {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def boundary (b : BootConfig) :=
  if b.limit.toNat % 2^30 = 0 then DirectMap.Loop.finishedPC else DirectMap.Enter.anotherPC

structure Reached (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) : Prop where
  live : Live s.mem b t.mem a word (count b)
  trace : ∃ u, Result img b s u r a x word ∧
    if b.limit.toNat % 2^30 = 0 then t = u
    else DirectMap.Enter.PostAt u t (a+4096) cursorDepth b.limit (offset (count b)) (tailPage b)

theorem Reached.first (h : Reached img b s t r a x word) :
    ∃ u, FirstMapping img b s u r a x word := by
  obtain ⟨_,⟨⟨u,first,_⟩,_⟩,_⟩ := h.trace
  exact ⟨u,first⟩

theorem Reached.gp (h : Reached img b s t r a x word) : t.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,⟨_,done⟩,post⟩ := h.trace
  split at post
  · rw [post,done.gp]
  exact (post.keeps 3 (by decide)).trans done.gp

theorem Reached.localPages (h : Reached img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Pages b t.mem (result b r a).cache.pending.reverse (result b r a).cache.count := by
  obtain ⟨_,first⟩ := h.first
  obtain ⟨away,pages⟩ := (first.install small).1.localPages p cov small
  exact h.live.pages away pages

theorem Reached.finished (h : Reached img b s t r a x word)
    (zero : b.limit.toNat % 2^30 = 0) :
    boundary b = DirectMap.Loop.finishedPC ∧ Loop.Ready t cursorDepth b.limit 0 ∧
      t.regs.get 10 = b.limit := by
  obtain ⟨_,⟨_,done⟩,eq⟩ := h.trace
  rw [ite_eq_left zero] at eq
  rw [eq,boundary,ite_eq_left zero]
  exact ⟨rfl,(done.finished zero).2⟩

theorem Reached.smaller (h : Reached img b s t r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    boundary b = DirectMap.Enter.anotherPC ∧
    t.regs.get 10 = direct (offset (count b)) ∧ t.regs.get 12 = left b (count b) ∧
    t.regs.get 21 = (tailPage b).tag ∧ t.regs.get 11 = Cursor.level b.limit := by
  obtain ⟨_,_,post⟩ := h.trace
  rw [ite_eq_right rest] at post
  rw [boundary,ite_eq_right rest]
  exact ⟨rfl,post.start,post.size,post.tag,post.current⟩

private theorem reuse : rows ++ DirectMap.Enter.rows ⊆ rows := by
  intro site hit
  rcases List.mem_append.mp hit with prior | entry
  · exact prior
  simp only [rows,inspectRows,List.mem_append,entry,or_true,true_or]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem reach (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) rows (boundary b)
      iprop(∃ t : State, ⌜Reached img b s t r a x word⌝ ∗ t.own cpu ∗ pages b real r a word) := by
  have path := complete (rsw := rsw) (real := real) cpu hc image p cov ram h small isa
  rw [terminal_eq] at path
  unfold boundary
  by_cases zero : b.limit.toNat % 2^30 = 0
  · rw [ite_eq_left zero] at path ⊢
    apply path.consequence .rfl
    iintro ⟨%t,%out,Ht,Hpages⟩
    iexists t
    iframe Ht Hpages
    ipureintro
    exact ⟨out.2.live,t,out,by rw [ite_eq_left zero]⟩
  rw [ite_eq_right zero] at path ⊢
  apply Replay.Program.embedTransition _ (fun _ hit => reuse hit)
  apply path.bind (own := fun v : State => iprop(v.own cpu ∗ pages b real r a word))
  intro v out
  obtain ⟨t,call,post⟩ := DirectMap.Enter.runAt cpu hc image (Tree.access cpu hc b rsw)
    (out.2.descend (Cursor.Range.ofPlan p cov) zero)
  rw [tailTarget] at call
  apply (call.frame _).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨out.2.descended p post,v,out,by rw [ite_eq_right zero]; exact post⟩

end M0.Runtime.Kspace.Table.Boot.Linear
