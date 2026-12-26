import M0.Runtime.Metadata.Arguments
import M0.Runtime.Geometry.Bounds
import M0.Runtime.Transport.Layout
import M0.Runtime.Template

/-! The prefix stops before any AP allocation. Replaying a prefix on
a partial state suffices for all compatible initial states. -/

namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace Metadata

def AtCall (b : BootConfig) (s : State) (n : Nat) : Prop :=
  ∃ t, program.run b.ram KA.nodeFind s n = some (Allocation.invoke,t) ∧ Arguments b t

def untilCall (b : BootConfig) (s : State) (budget : Nat) : Option Nat := do
  let hit ← Coverage.search program b.ram KA.nodeFind Allocation.invoke s budget
  if Arguments b hit.state then some hit.blocks else none

variable {b : BootConfig} {s t : State} {n budget : Nat}

theorem untilCall_sound (cert : untilCall b s budget = some n) : n ≤ budget ∧ AtCall b s n := by
  obtain ⟨hit,found,ok⟩ := Option.bind_eq_some_iff.mp cert
  split at ok
  · cases ok
    obtain ⟨bound,exec⟩ := Coverage.search_sound found
    refine ⟨bound, hit.state, ?_, by assumption⟩
    rw [← Coverage.run_eq,exec]
    rfl
  contradiction

theorem AtCall.simulate (p : AtCall b s n) (R : Simulation) (h : R.holds s t) : AtCall b t n := by
  obtain ⟨v,exec,args⟩ := p
  obtain ⟨w,lift,rel⟩ := R.run h exec
  exact ⟨w,lift,args.simulate R rel⟩

theorem AtCall.firmware (p : AtCall b s n) (fw : Nat) :
    AtCall {b with firmwareBytes := fw} s n := by
  obtain ⟨u,exec,args⟩ := p
  obtain ⟨a,c,d,⟨e,f,g,h,i,j,k,l,m,o,q,r,x,y⟩,⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉⟩,rs⟩ := args
  exact ⟨u,exec,a,c,d,⟨e,f,g,h,i,j,k,l,m,o,q,r,x,y⟩,⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉⟩,rs⟩

end Metadata

namespace Input
open View Metadata

variable [platform : Board] {dt e : File} {pa : PAddr} {fw fw' : Nat}
    (i : Input machine dt pa fw)

def callTemplate (xs : Pieces) (img : Image) (budget : Nat) : Option Nat :=
  let s := i.commonStart img
  let u := restrict xs s
  if valid xs pa dt = true ∧ View.separated u.mem ∧ View.separated s.mem then
    untilCall i.config u budget
  else none

variable {img : Image} {xs : Pieces} {budget n : Nat}

theorem Match.config_eq {other : Board} {j : Input other.hw e pa fw'}
    (h : Match (a := platform) (b := other) i j xs) :
    j.config = {i.config with firmwareBytes := fw'} := by
  have ram : i.resources.ram = j.resources.ram := h.bank
  have ids : i.resources.ids.length = j.resources.ids.length := h.count
  unfold config Resources.config
  simp only [ram,ids,h.size]

theorem fromCallTemplate {other : Board} (j : Input other.hw e pa fw')
    (h : Match (a := platform) (b := other) i j xs)
    (cert : @callTemplate platform dt pa fw i xs img budget = some n) :
    AtCall j.config (@commonStart other e pa fw' j img) n := by
  unfold callTemplate at cert
  dsimp only at cert
  split at cert
  · rename_i ok
    have lift := (untilCall_sound cert).2.simulate simulation (h.related ok.1 img ok.2.1 ok.2.2)
    rw [Match.config_eq (platform := platform) (other := other) i h]
    exact lift.firmware fw'
  contradiction

theorem familyCall {other : Board} (j : Input other.hw e pa fw') {total : Nat}
    (h : Match (a := platform) (b := other) i j xs)
    (cert : @callTemplate platform dt pa fw i xs img budget = some n)
    (valid : Geometry.Suitable i.config) (blocks : total = n + suffixBlocks i.config) :
    Geometry.Suitable j.config ∧ ∃ m, total = m + suffixBlocks j.config ∧
      AtCall j.config (@commonStart other e pa fw' j img) m := by
  refine ⟨?_, n, ?_,fromCallTemplate (platform := platform) (other := other) i j h cert⟩
  · rw [Match.config_eq (platform := platform) (other := other) i h]
    exact ⟨valid.before,valid.after,valid.capacity⟩
  rw [Match.config_eq (platform := platform) (other := other) i h]
  exact blocks

theorem spaceCommon (img : Image) (space : room i.config) :
    Allocation.Space i.config (i.commonStart img).mem := by
  rw [i.commonStart_eq img 0]
  exact Allocation.spaceBody i img _ _ _ (i.separatedBody img _ _ _ space)

theorem plan (h : Geometry.Suitable i.config) : Allocation.Plan i.config :=
  Allocation.fromInput i (i.validLayout h) (h.room i.supported.valid)

theorem linearBound (h : Allocation.Plan i.config) (mapped : pa.toNat + 40 ≤ 2^39) :
    metaStart i.config ≤ Allocation.linearLimit := by
  have addr : pa.toNat = i.config.dtbStart := (congrArg BitVec.toNat i.address.symm).trans i.supported.valid.dtb_toNat
  have := h.end_lt
  unfold Allocation.linearLimit
  omega

end Input
end M0.Runtime
