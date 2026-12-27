import M0.Runtime.Reloc.Family.Choices.Values
import M0.Runtime.Reloc.Family.Choices

/-! Match the child traversal to the status offsets once, before the
choice of enabled CPUs. A topology node consumes no status slot. -/
namespace M0.Runtime.Reloc.Feature.Choices
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def route (img : Image) (src base : File) (rs : List Round) (parent : Nat) :
    List Child.Item → List Round → Bool → Nat → Bool
  | [], rest, first, pos =>
    rest.isEmpty && !first && decide (pos+4 ≤ Fdt.word base 36) &&
    Census.clear rs (Fdt.word base 8 + pos) 4 && Node.Property.token base pos == 2
  | x::xs, rest, first, pos =>
    x.step.parent == parent && x.step.pos == pos &&
    match x.kind with
    | .topology =>
      Census.clear rs (x.step.name base) 8 && Child.Kind.topology.matchesFile img base first x.step &&
      route img src base rs parent xs rest false x.step.stop
    | .cpu _ =>
      match rest with
      | [] => false
      | r::tail => observes img src base rs x.step r.pos &&
        route img src base rs parent xs tail false x.step.stop

def covered (img : Image) (src base : File) (rs : List Round) (q : Child.Schedule) :=
  rs.all (fun r => r.pos+5 ≤ Fdt.word base 12) &&
  Census.clear rs (Fdt.word base 8) 4 && decide (Fdt.word base (Fdt.word base 8) ≠ 4) &&
  route img src base rs q.parent q.items rs true q.start

variable {img : Image} {src base dt : File} {rs : List Round}
    {parent expected pos k : Nat} {on : Nat → Bool}

theorem route_ok (a : Stable rs base dt)
    (statuses : ∀ r ∈ rs, Same dt (paint src r.pos (on r.pos)) r.pos 5)
    {xs : List Child.Item} {rest : List Round} {first : Bool}
    (ok : route img src base rs parent xs rest first pos = true)
    (sub : rest ⊆ rs)
    (total : k + ((rest.map Round.pos).filter on).length = expected) :
    Family.items img dt parent expected (xs.map (Family.classify img dt)) first pos k = true := by
  induction xs generalizing rest first pos k with
  | nil =>
    simp only [route,Bool.and_eq_true,List.isEmpty_iff] at ok
    obtain ⟨⟨⟨⟨rfl,nf⟩,lim⟩,clear⟩,stop⟩ := ok
    simp only [List.map_nil,List.filter_nil,List.length_nil,Nat.add_zero] at total
    rw [List.map_nil,Family.items,a.hdr 36 (by decide),a.tokenEq clear,total,stop,lim,nf]
    simp
  | cons x xs ih =>
    obtain ⟨s,kind⟩ := x
    rw [route.eq_def] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨p,q⟩,more⟩ := ok
    rw [List.map_cons,Family.items,Bool.and_eq_true]
    cases kind with
    | topology =>
      obtain ⟨pair,tail⟩ := Bool.and_eq_true_iff.mp more
      obtain ⟨clear,named⟩ := Bool.and_eq_true_iff.mp pair
      constructor
      · change (_ && _ && Child.Kind.topology.matchesFile img dt first s) = true
        have eq : Child.Kind.topology.matchesFile img dt first s =
            Child.Kind.topology.matchesFile img base first s := by
          rw [Child.Kind.matchesFile,Child.Kind.matchesFile,a.name,
            Census.stringEq (n := 8) (fun j hj => a.holes clear j hj)]
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨p,q⟩,eq.symm ▸ named⟩
      · exact ih tail sub total
    | cpu old =>
      cases rest with
      | nil => contradiction
      | cons r rest =>
        obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp more
        have seen := statuses r (sub (.head _))
        obtain ⟨enabled,good⟩ := a.classify test seen
        simp only [Family.classify,enabled,Child.Kind.matchesFile,good,Bool.and_true]
        refine ⟨Bool.and_eq_true_iff.mpr ⟨p,q⟩,ih tail (fun _ h => sub (.tail _ h)) ?_⟩
        cases e : on r.pos <;>
          simp [Child.Kind.delta,e] at total ⊢ <;> omega

theorem metadata_ok (on : Nat → Bool) {q : Child.Schedule}
    (a : Agreement (scanMask src) src base) (hs : Edit.packed src) (hp : Edit.packed base)
    (slots : Slots src rs) (ok : covered img src base rs q = true) :
    let dt := assign on base rs
    Family.metadata img dt (Family.schedule img dt q) ((rs.map Round.pos).filter on).length = true := by
  simp only [covered,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨names,clear⟩,tag⟩,path⟩ := ok
  have copy := unchanged on a slots
  have stable : Stable rs base (assign on base rs) :=
    ⟨copy.size.trans a.size.symm,fun j hj => (copy.hdr j hj).trans (a.hdr j hj).symm,
      fun h _ hj => Census.bytes on h hj,names⟩
  have values : ∀ r ∈ rs, Same (assign on base rs) (paint src r.pos (on r.pos)) r.pos 5 := by
    intro r hr
    have eq := readback on a hs hp slots r hr
    simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at eq
    exact ⟨by rw [paint,Edit.size,copy.size],fun j hj => by rw [Dtb.byte,Dtb.byte,eq j hj]⟩
  dsimp only
  have root := stable.word (k := 0) clear (by decide)
  rw [Nat.add_zero] at root
  rw [Family.metadata,Bool.and_eq_true,stable.hdr 8 (by decide),root]
  exact ⟨decide_eq_true tag,route_ok stable values path (List.Subset.refl _) (Nat.zero_add _)⟩

end M0.Runtime.Reloc.Feature.Choices

namespace M0.Runtime.Reloc.Family.CpuLayout
open MachCSL
variable {img : Image} {src base : File} {n : Nat}
    (l : CpuLayout img src base) (c : Certificate img src n)

/-- This check is independent of the choice of enabled CPUs. -/
def branches := Feature.Choices.covered img src base l.isa.plan.rounds c.route.children

theorem cpuCheck_of_branches (ok : l.branches c = true) (on : Nat → Bool) :
    l.cpuCheck on c = true :=
  Feature.Choices.metadata_ok on l.agreement l.source l.packed l.slots ok

end M0.Runtime.Reloc.Family.CpuLayout
