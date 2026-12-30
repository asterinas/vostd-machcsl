import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Proof
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Client
import M0.Runtime.Metadata.Scan.Route

/-! Discharge the final five instructions after publishing the PTE.
The restored state is independent of the encoding's A/D policy. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old : PAddr}
    {d k : Nat} {n : BitVec 16}

variable {w x : State} {r : RegMap} {word : PAddr} {i : Nat}
open Setup (sp parent slots)

/-- The two epilogues inspect only these fields of the enclosing
replacement call. The cursor level and old PTE are irrelevant. -/
structure Caller (s u : State) (d : Nat) : Prop where
  stack : u.regs.get 2 = parent d
  receiver : u.regs.get 8 = Enter.sp d + 24
  link : jumpPc (u.regs.get 1) = Replace.returnPC
  saved : Replace.Prologue.Saved (Replace.depth d) s.regs u.mem

theorem Caller.ofPost {va : PAddr} (prior : Replace.Post s u a d limit old va i) :
    Caller s u d :=
  ⟨prior.stack,prior.receiver,Return.link prior,prior.saved⟩

variable {l : Page} {base va : PAddr}

theorem visitWrites (room : Cursor.Room d) (lower : 256 ≤ d)
    (visit : Replace.Visit s u (Replace.depth d) l base va old i) :
    Writes s.mem u.mem (Replace.Pass.base (Replace.depth d)) 72 := by
  obtain ⟨_,_,save,read,pass⟩ := visit.trace
  have last := pass.writes
  rw [read.mem] at last
  exact Replace.frameWrites (s := s) (t := u) (Replace.layout room lower) save.writes last

theorem Caller.ofVisit (room : Cursor.Room d) (lower : 256 ≤ d)
    (visit : Replace.Visit s u (Replace.depth d) l base va old i)
    (receiver : s.regs.get 10 = Enter.sp d + 24) : Caller s u d := by
  obtain ⟨_,_,save,read,pass⟩ := visit.trace
  have last := pass.writes
  rw [read.mem] at last
  refine ⟨?_,?_,?_,save.saved.keep (Replace.layout room lower) last⟩
  · rw [pass.keeps 2 (by decide),read.keeps 2 (by decide),save.stack]; rfl
  · rw [pass.keeps 8 (by decide),read.receiver,save.keeps 10 (by decide),receiver]
  rw [pass.ra]
  decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s r d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (r.get 1)) (t.own cpu) ∧
      Post s t r :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h),post s r⟩

theorem valid (h : Ready s r d) :
    (contract (GF := GF) cpu s r).Valid phys K cpu cfg :=
  Route.valid cpu hc image access ⟨_,.exactRun (execute h),post s r⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Return
