import M0.Certificates.Family.Inventory

/-! Transfer reads and the processor count independently of the way
a traversal was certified. The unmodified bytes and the sampled status
strings determine all observations. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Feature Feature.Canonical

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

def Certifies (img : Image) (dt : File) : Prop :=
  ∀ r, Runtime.discover dt = some r → 0 < r.ids.length →
    Nonempty (Reloc.Certificate img dt r.ids.length)

/-- A certificate can use an independently constructed child schedule.
Only the sequence of observed status positions has to match the decoder. -/
structure ReadChecks {img : Image} {src : File} {n : Nat} {ms : Feature.Masks}
    (c : Family.Certificate img src n ms)
    (rs : List Round) : Prop where
  parser : parserClear (scanMask src) src = true
  inventory : Raw.inventory src = true
  positions : rs.map Round.pos = offsets src
  branches : Choices.coveredWith img src src (scanMask src)
    rs c.route.children = true
  samples : ∀ i ∈ offsets src, ∀ b, Fdt.cstr (paint src i b) i 5 = some (Raw.label b)

abbrev Cached {img : Image} {src : File} {n : Nat} {ms : Feature.Masks}
    (c : Family.Certificate img src n ms)
    (p : LoopProof img src) := ReadChecks c p.plan.rounds

variable {img : Image} {src dt : File} {n : Nat} {ms : Feature.Masks}
    {c : Family.Certificate img src n ms}
    {p : LoopProof img src}

theorem Agreement.agrees {h : Mask} (a : Agreement h src dt) : Family.agrees h src dt = true := by
  simp only [Family.agrees,matchesByte_iff,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]
  exact ⟨⟨a.size,a.header⟩,a.bytes⟩

theorem ReadChecks.transport {rs : List Round} (cache : ReadChecks c rs)
    (ok : Raw.compatible src dt = true)
    (probe : Agreement (scanMask src) src dt →
      (∀ x ∈ rs, hit src dt x.pos (Raw.on dt x.pos) = true) →
      0 < ((rs.map Round.pos).filter (Raw.on dt)).length →
      ∃ k masks, Feature.Verified img dt k masks) : Certifies img dt := by
  intro r read active
  have count := Raw.decoded cache.parser cache.inventory ok read
  obtain ⟨guarded,fields⟩ := Bool.and_eq_true_iff.mp ok
  have a := Agreement.check guarded
  have same := Raw.offsets_eq a cache.parser
  rw [Raw.count,same,← cache.positions] at count
  rw [same,List.all_eq_true] at fields
  have status : ∀ x ∈ rs, hit src dt x.pos (Raw.on dt x.pos) = true := by
    intro x hx
    have mem : x.pos ∈ offsets src := cache.positions ▸ List.mem_map_of_mem hx
    exact Raw.hit_of_encoded (fields _ mem) (cache.samples _ mem)
  rw [count] at active ⊢
  obtain ⟨_,_,verified⟩ := probe a status active
  refine ⟨c.reconfigure a (a.offset cache.parser) ?_ verified⟩
  refine Choices.metadata_of_reads (Raw.on dt) cache.branches a.size a.hdr
    (fun h _ hj => a.byte _ (Mask.sub (of_decide_eq_true h) hj)) ?_
  intro x hx
  have eq := status x hx
  simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at eq
  exact ⟨by rw [paint,Edit.size,a.size],fun j hj => by rw [Dtb.byte,Dtb.byte,eq j hj]⟩

theorem Cached.file (cache : Cached c p) (ok : Raw.compatible src dt = true) :
    Certifies img dt :=
  cache.transport ok fun a status active =>
    ⟨_,_,Feature.Plan.verify p.valid a (Raw.supports status active)⟩

/-- The executed ISA path suffices when the edits preserve every status.
No condition on unexecuted branches or join points is needed. -/
structure FixedStatuses {img : Image} {src : File} {n : Nat} {ms : Feature.Masks}
    (c : Family.Certificate img src n ms) : Prop where
  checks : ReadChecks c (rounds src (offsets src))
  encoded : ∀ i ∈ offsets src, Raw.encoded src i = true ∧ (probeMask src).outside i 5

theorem FixedStatuses.file (cache : FixedStatuses c)
    (scan : Agreement (scanMask src) src dt) (probe : Agreement (probeMask src) src dt) :
    Certifies img dt := by
  refine cache.checks.transport (Bool.and_eq_true_iff.mpr ⟨scan.agrees,?_⟩)
    (fun _ _ _ => ⟨_,_,c.probe_ok probe⟩)
  rw [Raw.offsets_eq scan cache.checks.parser,List.all_eq_true]
  intro i hi
  obtain ⟨ok,clear⟩ := cache.encoded i hi
  have eq : Fdt.cstr dt i 5 = Fdt.cstr src i 5 :=
    Census.stringEq (fun j hj => probe.byte _ (Mask.sub clear hj))
  simpa only [Raw.encoded,Raw.on,eq] using ok

end M0.Runtime.Reloc.Family
