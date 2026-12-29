import M0.Certificates.Family.Census

/-! Property lookup under arbitrary choices of enabled CPUs. A check of
the property headers suffices because the iterator skips their payloads.
Property names come from a strings block beyond all variable payloads. -/
namespace M0.Runtime.Reloc.Feature.Choices
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family
open Node.Property

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def avoids (mask : Mask) (i n : Nat) := decide (mask.outside i n)

def headers (mask : Mask) (base : File) (j : Nat) : Nat → Bool
  | 0 => true
  | fuel+1 =>
    avoids mask (Fdt.word base 8 + j) 12 &&
      (if token base j = 4 then headers mask base (j+4) fuel
       else token base j != 3 || headers mask base (afterItem base j) fuel)

structure Stable (mask : Mask) (base dt : File) : Prop where
  size : dt.size = base.size
  hdr : ∀ i, i+4 ≤ 40 → Fdt.word dt i = Fdt.word base i
  holes : ∀ {i n}, avoids mask i n = true → ∀ j < n, dt.byte (i+j) = base.byte (i+j)
  names : mask.before (Fdt.word base 12)

namespace Stable
variable {mask : Mask} {base dt : File} (a : Stable mask base dt)
include a

theorem word {i n k : Nat} (clear : avoids mask i n = true) (room : k+4 ≤ n) :
    Fdt.word dt (i+k) = Fdt.word base (i+k) := by
  have eq (j : Nat) (hj : j < 4) : dt.byte (i+k+j) = base.byte (i+k+j) := by
    rw [Nat.add_assoc]
    exact a.holes clear _ (by omega)
  simp only [Fdt.word,Fdt.be,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

theorem tokenEq {j : Nat} (clear : avoids mask (Fdt.word base 8 + j) 4 = true) :
    token dt j = token base j := by
  rw [Node.Property.token,Node.Property.token,a.hdr 8 (by decide)]
  exact a.word (k := 0) clear (by decide)

theorem namesEq (k j : Nat) :
    dt.byte (Fdt.word base 12 + k + j) = base.byte (Fdt.word base 12 + k + j) := by
  refine a.holes (n := j+1) ?_ _ (by omega)
  apply decide_eq_true
  have right (p : Hole) (endPos : p.start+p.size ≤ Fdt.word base 12) :
      p.outside (Fdt.word base 12 + k) (j+1) := .inr (by omega)
  exact ⟨right _ a.names.1,fun p hp => right _ (a.names.2 p hp)⟩

theorem lookupEq (i : Nat) : Node.Property.lookup dt i = Node.Property.lookup base i := by
  rw [Node.Property.lookup,Node.Property.lookup,a.hdr 12 (by decide),a.hdr 32 (by decide)]
  exact Census.stringEq (fun _ _ => a.namesEq _ _)

theorem keyEq (img : Image) (i : Nat) (q : PAddr) (n : Nat) :
    equalKey img dt (Fdt.word base 12 + i) q n =
    equalKey img base (Fdt.word base 12 + i) q n := by
  simp only [equalKey,Dtb.byte,a.namesEq]

theorem seek (img : Image) (q : PAddr) (n j fuel : Nat)
    (ok : headers mask base j fuel = true) :
    seekKey img dt q n j fuel = seekKey img base q n j fuel ∧
    ∀ pos, seekKey img base q n j fuel = some (some pos) → count dt pos = count base pos := by
  induction fuel generalizing j with
  | zero => exact ⟨rfl,by simp [seekKey]⟩
  | succ fuel ih =>
    rw [headers,Bool.and_eq_true] at ok
    have eq (k : Nat) (hk : k+4 ≤ 12) : token dt (j+k) = token base (j+k) := by
      rw [Node.Property.token,Node.Property.token,a.hdr 8 (by decide),← Nat.add_assoc]
      exact a.word ok.1 hk
    have tag : token dt j = token base j := eq 0 (by decide)
    have key : keyOff dt j = keyOff base j := eq 8 (by decide)
    have len : count dt j = count base j := eq 4 (by decide)
    have step : afterItem dt j = afterItem base j := by rw [afterItem,afterItem,len]
    by_cases nop : token base j = 4
    · have tail := ih (j+4) (by simpa [nop] using ok.2)
      constructor
      · simp only [seekKey,tag,nop,ite_true,a.hdr 36 (by decide),tail.1]
      intro pos h
      rw [seekKey,ite_eq_left nop] at h
      split at h
      · exact tail.2 _ h
      cases h
    by_cases valid : token base j = 3
    · have tail := ih (afterItem base j) (by simpa [nop,valid] using ok.2)
      constructor
      · simp only [seekKey,key,a.lookupEq,tag,nop,ite_false,step,a.hdr 36 (by decide),
          a.hdr 32 (by decide),a.hdr 12 (by decide),differentKey,a.keyEq,tail.1,
          Dtb.byte,a.namesEq]
        rfl
      · intro pos h
        rw [seekKey,ite_eq_right nop,ite_eq_left valid] at h
        obtain ⟨name,_,h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        case isFalse => cases h
        split at h
        · cases h; exact len
        split at h
        · exact tail.2 _ h
        cases h
    simp only [seekKey,tag,nop,valid,ite_false,a.hdr 36 (by decide)]
    split <;> simp

theorem find (img : Image) (q : PAddr) (n j fuel : Nat)
    (ok : headers mask base j fuel = true) :
    findKey img dt q n j fuel = findKey img base q n j fuel ∧
    ∀ pos, findKey img base q n j fuel = some pos → count dt pos = count base pos := by
  obtain ⟨eq,counts⟩ := a.seek img q n j fuel ok
  exact ⟨by rw [findKey,findKey,eq],fun pos h => counts pos (findKey_iff.mp h)⟩

theorem prop (img : Image) (q : PAddr) (n len j : Nat)
    (ok : headers mask base j (Fdt.word base 36 / 4) = true) :
    property img dt j q n len = property img base j q n len := by
  obtain ⟨eq,counts⟩ := a.find img q n j _ ok
  rw [property,property,a.hdr 36 (by decide),eq]
  cases hit : findKey img base q n j (Fdt.word base 36 / 4) with
  | none => rfl
  | some pos =>
    simp only [bind,Option.bind,Isa.dataPos,a.hdr 8 (by decide),a.size,counts pos hit]
    rfl

end Stable
end M0.Runtime.Reloc.Feature.Choices
