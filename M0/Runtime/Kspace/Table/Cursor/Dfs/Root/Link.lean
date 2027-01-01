import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Proof

/-! Traverse every requested root slot, recursively inspect its
zeroed child, and return with all visited child locks held. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Root
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Replenish.Cycle (Output RootPage)
open Start (Slice)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {b : BootConfig} {a z q : PAddr} {pool : FreeRAM} {out : Output}
    {page : RootPage b a pool out} {r : Slice} {d i n : Nat}
    {s t u v w : State} {j k : Fin 256} {m m' : Memory}

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc image p cov ram

theorem run (h : Ready s u d r page) (real : BootImage) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
      iprop(u.own cpu ∗ owned real a out) rows (Empty.exitPC s) iprop(t.own cpu ∗ owned real a out) ∧
      Post s u t d r page := by
  have access := Tree.access cpu hc b rsw
  have ready := Step.Ready.start h.start h.post
  obtain ⟨v,loop,_,done⟩ := Iterate.run cpu hc image access visitRows
    (fun _ => owned real a out) (fun i v => Live u v d r page i)
    (fun lo pt inv => visit (rsw := rsw) cpu hc image p cov ram h real lo pt inv)
    (fun live along => live.step along) ready (Nat.le_refl _) (Live.initial h)
  obtain ⟨w,tail,endState⟩ := Empty.finish cpu hc image access h.start.input (u := v)
    (done.trace.saved p h) ((done.regs 2 (by decide)).trans h.post.stack)
    ((done.regs 3 (by decide)).trans h.post.gp) ((done.regs 4 (by decide)).trans h.post.tp)
  exact ⟨w,Replay.Program.embedTransition (loop.append (tail.frame _)) coverage,
    endState.toRestored,by rw [endState.mem]; exact done.trace⟩

theorem valid (h : Ready s u d r page) (real : BootImage) :
    (contract (GF := GF) cpu real s u d r page).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) cpu hc image p cov ram h real
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.Cursor.Dfs.Root
