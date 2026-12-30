import M0.Runtime.FrameAllocator.Probe.Hit
import M0.Runtime.FrameAllocator.Insertion.Install
import M0.Runtime.FrameAllocator.ListId.Link

namespace M0.Runtime.FrameAllocator.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped Metadata Metadata.Borrow Allocation
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1150000

variable {b : BootConfig} {s t u : State} {lo id : PAddr} {k : Nat}

theorem Post.keep {issued : Bool} {a n x} (post : Post s t k id issued)
    (old : Report.Word s.mem a n x)
    (list : apart (field k) 8 a n)
    (counter : apart ListId.counter 8 a n := by decide +kernel)
    (scratch : apart (physical Insert.dst) 16 a n := by decide +kernel) :
    Report.Word t.mem a n x := by
  obtain ⟨_,_,one,two,three⟩ := post.trace
  exact three.keep (two.keep (one.keep old scratch) counter) list

def issued (u : State) (k : Nat) (id : PAddr) : State :=
  Insertion.Inspect.installed u Buddy.set k id

theorem available {reached : Bool} (h : Ready b s lo k id) (out : Checked s t k id 0 reached) :
    Word t.mem (field k) 8 0 :=
  out.writes.keep h.vacant (.inl (Nat.le_trans (by decide +kernel) (fieldAfter h.small)))

theorem storeRun (h : Ready b s lo k id) (out : Checked s t k id 0 true)
    (inc : ListId.Post t u id) :
    Early.run storePC u store imageBank = some (exitPC,issued u k id) := by
  exact Insertion.Inspect.storeRun (p := Insert.entry) (base := Buddy.set) (k := k)
    (xs := store) (by kernel_rfl) (by decide +kernel) (Buddy.legalVA h.small 24)
    ⟨_,available h out⟩ (out.compared rfl).1 (out.compared rfl).2.1 inc

theorem postHit (h : Ready b s lo k id) (out : Checked s t k id 0 true)
    (inc : ListId.Post t u id) : Post s (issued u k id) k id true := by
  obtain ⟨keep,tag,count⟩ := Insertion.Inspect.post (base := Buddy.set) (k := k)
    ⟨_,available h out⟩ (.inr (fieldAfter h.small)) out.keeps inc
  exact ⟨keep,tag,count,_,_,out.writes,inc.writes,Writes.store _ _ _ _⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s lo k id) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      (route b lo k) exitPC (t.own cpu) ∧ Post s t k id (assigned b lo k) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨t,run,out⟩ := inspect (rsw := rsw) cpu hc bank p cov ram h.toSearch h.vacant
  have counter := out.writes.keep h.counter (by decide +kernel)
  unfold route
  cases reached : assigned b lo k
  · rw [reached] at run out
    exact ⟨_,run,⟨out.keeps,available h out,counter,t.mem,t.mem,out.writes,
      .refl _ _ _,.refl _ _ _⟩⟩
  rw [reached] at run out
  obtain ⟨u,atomic,inc⟩ := ListId.path cpu hc bank access .probe (s := t) counter h.safe
  have store := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (storeRun h out inc)
  exact ⟨_,run.append (atomic.append store),postHit h out inc⟩

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s lo k id) :
    (contract (GF := GF) cpu b s lo k id).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,exec,out⟩ := path (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.FrameAllocator.Probe
