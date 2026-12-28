import M0.Safety.Requirements
import M0.Safety.Spill

/-! Try the last page-aligned DTB placement below both the end of RAM
and the bootstrap direct-map ceiling. Moving the DTB upward makes the
adjacent high interval larger. Only a successful check gives a handoff. -/
namespace M0.Runtime.DtbPlacement
open MachCSL

def chooseSpill (img : Image) (dt : File) (r : Resources) (fw : Nat)
    (wanted : Option Nat) : Option Handoff := do
  let hid ← r.ids.find? (allowed wanted false)
  let last := min (r.ram.limit - dt.size - 4096) (2^39 - dt.size)
  let pa := BitVec.ofNat 64 (last / 4096 * 4096)
  guard (Geometry.Crossing (r.config dt pa fw))
  guard (adaptiveFits r.required img dt pa fw hid = true)
  return ⟨pa,hid⟩

theorem chooseSpill_ok {m : MachineConfig} {img : Image} {dt : File} {r : Resources}
    {fw : Nat} {wanted : Option Nat} {s : Handoff} (read : discover dt = some r)
    (host : r.Covered m) (hit : chooseSpill img dt r fw wanted = some s) :
    acceptsId wanted s.hid ∧
    ∃ t : Selection m dt s.pa fw s.hid, img.fits t.input.config = true ∧
      Reset.pc.toNat + Reset.size ≤ t.input.config.kernelFloor ∧ Geometry.Crossing t.input.config := by
  obtain ⟨id,pick,rest⟩ := Option.bind_eq_some_iff.mp hit
  have good := List.find?_some pick
  unfold allowed at good
  obtain ⟨_,cross,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,check,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  rw [guard] at cross check
  split at cross <;> try contradiction
  split at check <;> try contradiction
  rename_i geo ok
  obtain ⟨sel,elf,stub,_⟩ := adaptiveFits_iff.mp ok
  refine ⟨(of_decide_eq_true good).1,
    ⟨sel.input.expand m host.1 host.2,sel.index,sel.selected⟩,elf,stub,?_⟩
  have eq := Option.some.inj (sel.input.decoded.symm.trans read)
  change Geometry.Crossing (sel.input.resources.config dt _ fw)
  rw [eq]
  exact geo

end M0.Runtime.DtbPlacement
