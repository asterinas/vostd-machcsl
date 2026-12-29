import M0.Certificates.Family.Layout

/-! Transport property searches in the unchanged suffix of a DTB.
The proof also bounds the returned position, so the caller can use it
to read the property value without another trace. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Node.Property

def finish (src : File) := (bank src).start + (bank src).size

namespace Layout
variable {src dt : File} (a : Layout src dt)
include a

theorem tailByte {i : Nat} (hi : finish src ≤ i) : Dtb.byte dt i = Dtb.byte src i :=
  a.octet i (.inr hi)

theorem tailAdd {i : Nat} (hi : finish src ≤ i) (k : Nat) :
    Dtb.byte dt (i+k) = Dtb.byte src (i+k) :=
  a.tailByte (Nat.le_trans hi (Nat.le_add_right _ k))

theorem cstr {i : Nat} (hi : finish src ≤ i) (n : Nat) : Fdt.cstr dt i n = Fdt.cstr src i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Fdt.cstr,Fdt.cstr,a.byte i (.inr hi),ih (by omega)]

theorem equalKey {i : Nat} (hi : finish src ≤ i) (img : Image) (q : PAddr) (n : Nat) :
    Reloc.equalKey img dt i q n = Reloc.equalKey img src i q n := by
  simp only [Reloc.equalKey,a.tailAdd hi]

theorem token {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    Node.Property.token dt j = Node.Property.token src j := by
  rw [Node.Property.token,Node.Property.token,a.hdr 8 (by decide),a.word _ (.inr hj)]

theorem count {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    Node.Property.count dt j = Node.Property.count src j := by
  rw [Node.Property.count,Node.Property.count,a.token (by omega)]

theorem key {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    keyOff dt j = keyOff src j := by
  rw [keyOff,keyOff,a.token (by omega)]

theorem nextPos {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    afterItem dt j = afterItem src j := by
  rw [afterItem,afterItem,a.count hj]

theorem names (hs : finish src ≤ Fdt.word src 12) (i : Nat) :
    Node.Property.lookup dt i = Node.Property.lookup src i := by
  rw [Node.Property.lookup,Node.Property.lookup,a.hdr 12 (by decide),a.hdr 32 (by decide),
    a.cstr (by omega)]

variable (hs : finish src ≤ Fdt.word src 12)
include hs

theorem seek (img : Image) (q : PAddr) (n j fuel : Nat) (hj : finish src ≤ Fdt.word src 8 + j) :
    seekKey img dt q n j fuel = seekKey img src q n j fuel := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    have more : finish src ≤ Fdt.word src 8 + afterItem src j := by unfold afterItem; omega
    have str : finish src ≤ Fdt.word src 12 + keyOff src j := by omega
    simp only [seekKey,a.key hj,a.names hs,a.token hj,a.nextPos hj,a.hdr 36 (by decide),
      a.hdr 32 (by decide),a.hdr 12 (by decide),differentKey,a.equalKey str,a.tailAdd str,ih _ more,
      ih (j+4) (by omega)]
    rfl

theorem find (img : Image) (q : PAddr) (n j fuel : Nat) (hj : finish src ≤ Fdt.word src 8 + j) :
    findKey img dt q n j fuel = findKey img src q n j fuel := by
  rw [findKey,findKey,a.seek hs _ _ _ _ _ hj]

omit a hs in
theorem lower {img : Image} {q : PAddr} {n j pos fuel : Nat}
    (ok : findKey img src q n j fuel = some pos) : j ≤ pos := by
  rw [findKey_iff] at ok
  induction fuel generalizing j with
  | zero => cases ok
  | succ fuel ih =>
    rw [seekKey] at ok
    split at ok
    · split at ok
      · exact Nat.le_trans (Nat.le_add_right _ 4) (ih ok)
      cases ok
    split at ok
    case isFalse => split at ok <;> cases ok
    obtain ⟨name,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    case isFalse => cases ok
    split at ok
    · cases ok; exact Nat.le_refl _
    split at ok
    · have x := ih ok
      unfold afterItem at x
      omega
    cases ok

theorem prop (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j)
    (q : PAddr) (n len : Nat) : property img dt j q n len = property img src j q n len := by
  rw [property,property,a.hdr 36 (by decide),a.find hs _ _ _ _ _ hj]
  cases eq : findKey img src q n j (Fdt.word src 36 / 4) with
  | none => rfl
  | some pos =>
    have bound := lower eq
    simp only [bind,Option.bind]
    rw [Isa.dataPos,Isa.dataPos,a.hdr 8 (by decide),a.count (j := pos) (by omega),a.size]

theorem any (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j)
    (q : PAddr) (n len : Nat) (f : File → Nat → Bool)
    (same : ∀ i, finish src ≤ i → f dt i = f src i) :
    (property img dt j q n len).any (f dt) = (property img src j q n len).any (f src) := by
  rw [a.prop hs img hj]
  cases eq : property img src j q n len with
  | none => rfl
  | some i =>
    obtain ⟨pos,look,ok⟩ := Option.bind_eq_some_iff.mp eq
    have bound := lower look
    dsimp only at ok
    split at ok
    · cases ok
      exact same _ (by unfold Isa.dataPos; omega)
    · cases ok

end Layout
end M0.Runtime.Reloc.Family
