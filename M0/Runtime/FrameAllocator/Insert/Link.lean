import M0.Runtime.FrameAllocator.Insert.Proof
import M0.Runtime.FrameAllocator.Resolve.Link

namespace M0.Runtime.FrameAllocator.Insert
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t : State} {lo : PAddr} {k : Nat}

theorem post (h : Ready s lo k) (out : Resolve.Post b (called s k) t dst lo) :
    Post s (resolved t lo) lo k := by
  have first := pushWrites s
  have second := (maskWrites s k).trans out.writes
  refine ⟨out.keeps 2 (by decide),(out.keeps 3 (by decide)).trans h.gp,rfl,rfl,rfl,
    out.keeps 18 (by decide),out.keeps 19 (by decide),out.keeps 27 (by decide),?_,
    fun hit => second.has (first.has (h.space hit)),_,first,second⟩
  exact (Callee.Frame.saved (s := s) h.space layout).keep second

theorem runAfter (h : Ready s lo k) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b lo) :
    ∃ t, Early.run testPC (shifted s k) after imageBank = some (exitPC,t) ∧ Post s t lo k := by
  obtain ⟨t,exec,out⟩ := Resolve.run (ready h pub f)
  rw [Resolve.trace_hit f] at exec
  have last := resumeRun (t := t) (out.keeps 2 (by decide)) (out.hit f)
  exact ⟨_,Early.run_chain (Early.run_chain (setupRun h) exec) last,post h out⟩

theorem Post.keep {a n x} (out : Post s t lo k) (old : Report.Word s.mem a n x)
    (save : apart (physical (sp+88)) 104 a n := by decide +kernel)
    (scratch : apart (physical dst) 16 a n := by decide +kernel) :
    Report.Word t.mem a n x := by
  obtain ⟨_,one,two⟩ := out.trace
  exact two.keep (one.keep old save) scratch

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s lo k) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b lo) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t lo k := by
  have save := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (start h)
  have shift := Buddy.shift cpu hc access shiftPC 19 shiftRow (s := initial s) (k := k)
    rfl h.order h.small
  obtain ⟨t,exec,out⟩ := runAfter h pub f
  have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  exact ⟨_,(save.append shift).append finish,out⟩

theorem valid (h : Ready s lo k) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b lo) :
    (contract (GF := GF) cpu s lo k).Valid phys K cpu cfg := by
  obtain ⟨t,exec,out⟩ := path cpu hc bank access h pub f
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.FrameAllocator.Insert
