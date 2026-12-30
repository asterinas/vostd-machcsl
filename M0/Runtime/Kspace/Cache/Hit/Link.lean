import M0.Runtime.Kspace.Cache.Hit.Contents
import M0.Runtime.Kspace.Cache.Debit.Link

/-! A complete path from the cache borrow to the saved return PC.
The client can either supply the two words actually read or describe
the entire initialized prefix for compositional reasoning. -/
namespace M0.Runtime.Kspace.Cache.Hit
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {r : RegMap}
    {a old : PAddr} {i : Fin 12} {xs : List PAddr} {n : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem run (h : Ready r s i a old) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (exitPC r) (t.own cpu) ∧
      Post r s t i a old := by
  have cache := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute h)
  obtain ⟨u,charge,out⟩ := Debit.run cpu hc bank access (debit h)
  obtain ⟨t,last,done⟩ := Restore.run (restore h out)
  have pop := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ last
  exact ⟨t,(cache.append charge).append pop,post h out done⟩

theorem takeLast (caller : Caller r s old) (contents : Contents s.mem (xs ++ [a])) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (exitPC r) (t.own cpu) ∧
      Post r s t contents.index a old ∧ Contents t.mem xs := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access (contents.ready caller)
  exact ⟨t,path,out,contents.pop out⟩

theorem takeBatch (caller : Caller r s old) (contents : Contents s.mem (batch a (n+1)))
    (cap : n < 7) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (exitPC r) (t.own cpu) ∧
      Post r s t ⟨n,by omega⟩ (value a n) old ∧ Contents t.mem (batch a n) := by
  rw [batch_succ] at contents
  obtain ⟨t,path,out,rest⟩ := takeLast cpu hc bank access caller contents
  have eq : contents.index = ⟨n,by omega⟩ := by
    apply Fin.ext
    simp [Contents.index,batch]
  rw [eq] at out
  exact ⟨t,path,out,rest⟩

theorem valid (h : Ready r s i a old) :
    (contract (GF := GF) cpu r s i a old).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Cache.Hit
