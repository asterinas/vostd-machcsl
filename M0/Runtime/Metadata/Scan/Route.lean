import M0.Runtime.Metadata.Borrow.Segment.Contract
import M0.Runtime.Program
import M0.Runtime.Allocation.Stack

/-! Local control-flow proofs can choose a route from the caller's
state. Code ownership checks all the sites, while execution checks
the sites encountered in order, including repeated visits. -/
namespace M0.Runtime.Metadata
open MachCSL M0.Early M0.Mapped Allocation
open Iris Iris.BI Iris.ProofMode

def Route (xs : List Site) (pc : PAddr) (s : State) (pf : PAddr) (t : State) : Prop :=
  ∃ ys, ys ⊆ xs ∧ Early.run pc s ys imageBank = some (pf,t)

namespace Route
variable {xs ys : List Site} {pc mid pf : PAddr} {s t u : State}

theorem exactRun (h : Early.run pc s xs imageBank = some (pf,t)) :
    Route xs pc s pf t := ⟨_,List.Subset.refl _,h⟩

theorem grow (h : Route xs pc s pf t) (sub : xs ⊆ ys) : Route ys pc s pf t := by
  obtain ⟨_,incl,run⟩ := h
  exact ⟨_,incl.trans sub,run⟩

theorem left (h : Route xs pc s pf t) (ys : List Site) : Route (xs++ys) pc s pf t :=
  h.grow (fun _ hi => List.mem_append_left ys hi)

theorem right (xs : List Site) (h : Route ys pc s pf t) : Route (xs++ys) pc s pf t :=
  h.grow (fun _ hi => List.mem_append_right xs hi)

theorem thenRun (h : Route xs pc s mid u) (k : Route xs mid u pf t) :
    Route xs pc s pf t := by
  obtain ⟨_,first,run⟩ := h
  obtain ⟨_,last,rest⟩ := k
  exact ⟨_,fun _ hit => (List.mem_append.mp hit).elim (first ·) (last ·),Early.run_chain run rest⟩

theorem append (h : Route xs pc s mid u) (k : Route ys mid u pf t) :
    Route (xs++ys) pc s pf t :=
  (h.left ys).thenRun (k.right xs)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Route xs pc s pf t) :
    Binary.path phys K cpu cfg pc (s.own cpu) (Early.code xs) pf (t.own cpu) := by
  obtain ⟨_,sub,run⟩ := h
  exact Replay.Program.embedTransition (Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ run)
    (List.map_subset _ sub)

theorem valid {post : State → Prop} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : ∃ t, Route xs pc s pf t ∧ post t) :
    (Borrow.Segment.contract (GF := GF) cpu pc pf xs s post).Valid phys K cpu cfg := by
  obtain ⟨t,route,done⟩ := h
  unfold Binary.Contract.Valid
  dsimp only [Borrow.Segment.contract]
  apply Binary.path.consequence (route.path cpu hc bank access) .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact done

end Route
end M0.Runtime.Metadata
