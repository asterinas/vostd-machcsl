import M0.Certificates.Family.Inventory

/-! Transfer one layout proof to any externally supplied file with the
same immutable bytes. Nothing depends on the way the file was produced. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Feature Feature.Canonical

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

/-- Additional checks on the template only. Every property read by the
counter is separated from *all* variable fields, except status itself. -/
structure Uniform (img : Image) (src : File) : Prop where
  ready : FromFile.Ready img src
  parser : parserClear (scanMask src) src = true
  inventory : Raw.inventory src = true
  branches : Choices.coveredWith img src src (scanMask src)
    (Canonical.layout src).rounds (FromFile.route src).children = true
  samples : ∀ i ∈ offsets src, ∀ b, Fdt.cstr (paint src i b) i 5 = some (Raw.label b)

namespace Uniform
variable {src dt : File} {img : Image}

private def forCount (u : Uniform img src) (ok : Raw.compatible src dt = true) (active : 0 < Raw.count dt) :
    Reloc.Certificate img dt (Raw.count dt) := by
  obtain ⟨agree,fields⟩ := Bool.and_eq_true_iff.mp ok
  have a := Agreement.check agree
  have same := Raw.offsets_eq a u.parser
  have eq : Raw.count dt = (((Canonical.layout src).rounds.map Round.pos).filter (Raw.on dt)).length := by
    rw [Raw.count,same,Raw.positions_eq]
  rw [same,List.all_eq_true] at fields
  have read : ∀ r ∈ (Canonical.layout src).rounds, hit src dt r.pos (Raw.on dt r.pos) = true := by
    intro r hr
    have mem : r.pos ∈ offsets src := Raw.positions_eq src ▸ List.mem_map_of_mem hr
    exact Raw.hit_of_encoded (fields _ mem) (u.samples _ mem)
  rw [eq] at active ⊢
  refine u.ready.certificate.reconfigure a (a.offset u.parser) ?_
    (Feature.Plan.verify (Canonical.sound u.ready.isa) a (Raw.supports read active))
  refine Choices.metadata_of_reads (Raw.on dt) u.branches a.size a.hdr
    (fun h _ hj => a.byte _ (Mask.sub (of_decide_eq_true h) hj)) ?_
  intro r hr
  have h := read r hr
  simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  exact ⟨by rw [paint,Edit.size,a.size],fun j hj => by rw [Dtb.byte,Dtb.byte,h j hj]⟩

/-- The count comes from the independent decoder, without an extra
hypothesis about the program's return value. -/
def instantiate (u : Uniform img src) (ok : Raw.compatible src dt = true)
    {r : Resources} (read : Runtime.discover dt = some r) (active : 0 < r.ids.length) :
    Reloc.Certificate img dt r.ids.length := by
  have eq := Raw.decoded u.parser u.inventory ok read
  rw [eq] at active ⊢
  exact u.forCount ok active

end Uniform

end M0.Runtime.Reloc.Family
