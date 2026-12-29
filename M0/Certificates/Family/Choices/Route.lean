import M0.Certificates.Family.Choices.Values
import M0.Certificates.Family.Choices

/-! Match the child traversal to the status offsets once, before the
choice of enabled CPUs. A topology node consumes no status slot. -/
namespace M0.Runtime.Reloc.Feature.Choices
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def route (img : Image) (src base : File) (mask : Mask) (parent : Nat) :
    List Child.Item → List Round → Bool → Nat → Bool
  | [], rest, first, pos =>
    rest.isEmpty && !first &&
      Runtime.Iterator.endCheck base pos (fun i => avoids mask (Fdt.word base 8 + i) 4)
  | x::xs, rest, first, pos =>
    x.step.parent == parent && x.step.pos == pos &&
    match x.kind with
    | .topology =>
      avoids mask (Classify.base (x.step.name base)) (Classify.span (x.step.name base) x.step.length + 1) &&
      Child.Kind.topology.matchesFile img base first x.step &&
      route img src base mask parent xs rest false x.step.stop
    | .cpu _ =>
      match rest with
      | [] => false
      | r::tail => observes img src base mask x.step r.pos &&
        route img src base mask parent xs tail false x.step.stop

def coveredWith (img : Image) (src base : File) (mask : Mask)
    (rs : List Round) (q : Child.Schedule) :=
  decide (mask.before (Fdt.word base 12)) &&
  route img src base mask q.parent q.items rs true q.start

def statusMask (rs : List Round) : Mask := ⟨⟨0,0⟩,rs.map (fun r => ⟨r.pos,5⟩)⟩

def covered (img : Image) (src base : File) (rs : List Round) (q : Child.Schedule) :=
  coveredWith img src base (statusMask rs) rs q

variable {img : Image} {src base dt : File} {rs : List Round}
    {parent expected pos k : Nat} {on : Nat → Bool}

theorem Stable.terminal {mask : Mask} (a : Stable mask base dt)
    (ok : Runtime.Iterator.endCheck base pos (fun i => avoids mask (Fdt.word base 8 + i) 4) = true) :
    Runtime.Iterator.endCheck dt pos = true := by
  unfold Runtime.Iterator.endCheck at *
  rw [a.hdr 36 (by decide)]
  generalize (Fdt.word base 36 - pos) / 4 = fuel at *
  induction fuel generalizing pos with
  | zero => contradiction
  | succ _ ih =>
    rw [Runtime.Iterator.terminal,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨clear,room⟩,stop⟩ := ok
    rw [Runtime.Iterator.terminal,a.hdr 36 (by decide),a.tokenEq clear,room]
    simp only [Bool.true_and,Bool.or_eq_true,Bool.and_eq_true] at stop ⊢
    exact stop.imp_right fun h => ⟨h.1,ih h.2⟩

theorem Stable.topology {mask : Mask} (a : Stable mask base dt)
    {s : Child.Step} {first : Bool}
    (clear : avoids mask (Classify.base (s.name base)) (Classify.span (s.name base) s.length + 1) = true) :
    Child.Kind.topology.matchesFile img dt first s =
      Child.Kind.topology.matchesFile img base first s := by
  have text (j : Nat) (hj : j < s.length+1) :
      dt.byte (s.name base+j) = base.byte (s.name base+j) := by
    have eq := a.holes clear (s.name base % 8 + j) (by unfold Classify.span; omega)
    rwa [show Classify.base (s.name base) + (s.name base % 8 + j) = s.name base+j by
      unfold Classify.base; omega] at eq
  rw [Child.Kind.matchesFile,Child.Kind.matchesFile,a.name,
    Classify.topology,Classify.topology,Classify.short,Classify.short,
    Census.stringEq text,Classify.check_eq a.size (fun j hj => a.holes clear j (by omega))]

theorem route_ok {mask : Mask} (a : Stable mask base dt)
    (statuses : ∀ r ∈ rs, Same dt (paint src r.pos (on r.pos)) r.pos 5)
    {xs : List Child.Item} {rest : List Round} {first : Bool}
    (ok : route img src base mask parent xs rest first pos = true)
    (sub : rest ⊆ rs)
    (total : k + ((rest.map Round.pos).filter on).length = expected) :
    Family.items img dt parent expected (xs.map (Family.classify img dt)) first pos k = true := by
  induction xs generalizing rest first pos k with
  | nil =>
    simp only [route,Bool.and_eq_true,List.isEmpty_iff] at ok
    obtain ⟨⟨rfl,nf⟩,closed⟩ := ok
    simp only [List.map_nil,List.filter_nil,List.length_nil,Nat.add_zero] at total
    change (!first && k == expected && Runtime.Iterator.endCheck dt pos) = true
    simp only [nf,total,a.terminal closed,beq_self_eq_true,Bool.and_self]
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
        have eq := a.topology (img := img) (first := first) (s := s) clear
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

/-- Derive the actual enabled count for the compiled iterator. No branch
or property lookup needs to be rechecked on the target. -/
theorem metadata_of_reads (on : Nat → Bool) {q : Child.Schedule} {mask : Mask}
    (ok : coveredWith img src base mask rs q = true)
    (size : dt.size = base.size)
    (header : ∀ i, i+4 ≤ 40 → Fdt.word dt i = Fdt.word base i)
    (bytes : ∀ {i n}, avoids mask i n = true → ∀ j < n, dt.byte (i+j) = base.byte (i+j))
    (values : ∀ r ∈ rs, Same dt (paint src r.pos (on r.pos)) r.pos 5) :
    Family.metadata img dt (Family.schedule img dt q) ((rs.map Round.pos).filter on).length = true := by
  obtain ⟨names,path⟩ := Bool.and_eq_true_iff.mp ok
  have stable : Stable mask base dt := ⟨size,header,bytes,of_decide_eq_true names⟩
  exact route_ok stable values path (List.Subset.refl _) (Nat.zero_add _)

theorem metadata_ok (on : Nat → Bool) {q : Child.Schedule}
    (a : Agreement (scanMask src) src base) (hs : Edit.packed src) (hp : Edit.packed base)
    (slots : Slots src rs) (ok : covered img src base rs q = true) :
    let dt := assign on base rs
    Family.metadata img dt (Family.schedule img dt q) ((rs.map Round.pos).filter on).length = true := by
  have copy := unchanged on a slots
  refine metadata_of_reads on ok (copy.size.trans a.size.symm)
    (fun j hj => (copy.hdr j hj).trans (a.hdr j hj).symm) ?_ ?_
  · intro i n h j hj
    apply Census.bytes on _ hj
    rw [Census.clear,List.all_eq_true]
    intro r hr
    have out := (of_decide_eq_true h).2 ⟨r.pos,5⟩ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    simpa [Hole.outside] using out
  · intro r hr
    have eq := readback on a hs hp slots r hr
    simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at eq
    exact ⟨by rw [paint,Edit.size,copy.size],fun j hj => by rw [Dtb.byte,Dtb.byte,eq j hj]⟩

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
