import M0.Certificates.Family.Active

/-! A reusable layout can come from the shared patterns, a fresh traversal
or an executed probe covering every possible nonempty selection. Keep
the witnesses inside the proof so a collection of layouts does not need
a separate function assigning a plan to each source. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Feature Feature.Canonical

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

/-- Transfer an edit through a checked representative. The intermediate
file must expose the same scan mask. Otherwise its editable fields
could cover bytes that the original parser reads. -/
theorem Raw.compatible_trans {src base dt : File}
    (first : Raw.compatible src base = true) (mask : scanMask base = scanMask src)
    (second : Raw.compatible base dt = true) : Raw.compatible src dt = true := by
  have a := Agreement.check (Bool.and_eq_true_iff.mp first).1
  obtain ⟨same,encoded⟩ := Bool.and_eq_true_iff.mp second
  rw [mask] at same
  have b := Agreement.check same
  have full : Agreement (scanMask src) src dt :=
    ⟨b.size.trans a.size,fun j hj => (b.header j hj).trans (a.header j hj),
     fun j hj out => (b.bytes j (a.size.symm ▸ hj) out).trans (a.bytes j hj out)⟩
  exact Bool.and_eq_true_iff.mpr ⟨full.agrees,encoded⟩

structure Uniform (img : Image) (src : File) : Prop where
  parser : parserClear (scanMask src) src = true
  inventory : Raw.inventory src = true
  samples : ∀ i ∈ offsets src, ∀ b, Fdt.cstr (paint src i b) i 5 = some (Raw.label b)
  outside : ∀ {i}, i ∈ offsets src → (probeMask src).outside i 5
  instantiate : ∀ {dt}, Raw.compatible src dt = true → Certifies img dt

namespace Uniform
variable {src dt : File} {img : Image}

theorem loop {n : Nat} {c : Certificate img src n} {p : LoopProof img src}
    (checks : Cached c p) (stable : p.plan.stable src = true) : Uniform img src := by
  refine ⟨checks.parser,checks.inventory,checks.samples,?_,fun {_} => checks.file⟩
  intro i hi
  rw [← checks.positions] at hi
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hi
  exact (of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp stable).2 r mem)).2

theorem single {n i : Nat} {ms : Feature.Masks} {c : Certificate img src n ms}
    (checks : FixedStatuses c) (one : offsets src = [i]) (on : Raw.on src i = true) :
    Uniform img src :=
  ⟨checks.checks.parser,checks.checks.inventory,checks.checks.samples,
    fun {_} h => (checks.encoded _ h).2,fun {_} => checks.singleton one on⟩

/-- Construct the ordinary case without revealing the shared route
or block counts in the hardware-level interface. -/
theorem of_ready {p : Feature.Plan} (ready : FromFile.Ready img src p)
    (parser : parserClear (scanMask src) src = true)
    (inventory : Raw.inventory src = true)
    (branches : Choices.coveredWith img src src (scanMask src)
      p.rounds (FromFile.route src).children = true)
    (samples : ∀ i ∈ offsets src, ∀ b, Fdt.cstr (paint src i b) i 5 = some (Raw.label b)) :
    Uniform img src :=
  .loop (c := ready.certificate) (p := ⟨p,ready.isa⟩)
    ⟨parser,inventory,ready.positions,branches,samples⟩ ready.stable

/-- A layout may be represented by a source with all CPUs disabled.
Transfer the universal proof from another representative. Both masks
and every byte outside the scan mask are checked on the actual files. -/
theorem rebase (u : Uniform img src) (ok : Raw.compatible src dt = true)
    (scan : scanMask dt = scanMask src) (probe : probeMask dt = probeMask src)
    (parser : parserClear (scanMask dt) dt = true) (inventory : Raw.inventory dt = true)
    (samples : ∀ i ∈ offsets dt, ∀ b, Fdt.cstr (paint dt i b) i 5 = some (Raw.label b)) :
    Uniform img dt := by
  have a := Agreement.check (Bool.and_eq_true_iff.mp ok).1
  refine ⟨parser,inventory,samples,?_,?_⟩
  · intro i hi
    rw [probe]
    rw [Raw.offsets_eq a u.parser] at hi
    exact u.outside hi
  exact fun {_} hit => u.instantiate (Raw.compatible_trans ok scan hit)

end Uniform
end M0.Runtime.Reloc.Family
