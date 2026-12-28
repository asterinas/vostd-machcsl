import MachCSL.TsoMem

/-! Physical memory at power-on. The power thread carries the immutable loader
output through all generations. A client may supply a sparse image or use
`BootImage.ofBytes` for a contiguous segment with zero-filled RAM elsewhere. -/

namespace MachCSL

variable [platform : Board]

structure BootImage where
  byte : Nat → BitVec 8

def BootImage.ofBytes (base : Nat) (bytes : Array (BitVec 8)) : BootImage where
  byte n := if n < base then 0 else bytes[n - base]?.getD 0

theorem BootImage.ofBytes_get (base : Nat) (bytes : Array (BitVec 8)) (i : Nat)
    (h : i < bytes.size) : (ofBytes base bytes).byte (base + i) = bytes[i] := by
  simp [ofBytes, Array.getElem?_eq_getElem h, Nat.not_lt.mpr (Nat.le_add_right base i)]

theorem BootImage.ofBytes_zero (base : Nat) (bytes : Array (BitVec 8)) (n : Nat)
    (h : n < base ∨ base + bytes.size ≤ n) : (ofBytes base bytes).byte n = 0 := by
  by_cases hn : n < base
  · simp [ofBytes, hn]
  · have hsize : bytes.size ≤ n - base := by omega
    simp [ofBytes, hn, Array.getElem?_eq_none hsize]

variable (image : BootImage)

namespace RamBank

variable (bank : RamBank) (image : BootImage)

/-- The RAM cells, one per address, at their loaded bytes. -/
def bootImageList : List (PAddr × BitVec 8) :=
  (List.range' bank.base (bank.size)).map fun n => (BitVec.ofNat 64 n, image.byte n)

/-- What the boot image is (Rocq `boot_facts`' two memory clauses): exactly
the RAM addresses, each at its loaded byte. -/
def BootImageSpec (m : Mem) : Prop :=
  ∀ a : PAddr, m[a]? = if bank.contains a 1 then some (image.byte a.toNat) else none

theorem bootImageList_distinct (valid : bank.Valid) :
    (bootImageList bank image).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
  unfold bootImageList
  rw [List.pairwise_map]
  refine (List.nodup_range' (s := bank.base) (n := bank.size)).imp_of_mem ?_
  intro n m hn hm hne heq
  rw [List.mem_range'_1] at hn hm
  have he : BitVec.ofNat 64 n = BitVec.ofNat 64 m := Std.LawfulEqCmp.eq_of_compare heq
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  have hb : bank.base + bank.size ≤ 2^64 := valid.fits
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact hne this

/-- The RAM list, as a map, meets the spec. -/
theorem bootImageList_spec (valid : bank.Valid) : BootImageSpec bank image (Std.ExtTreeMap.ofList (bootImageList bank image) compare) := by
  intro a
  by_cases h : bank.contains a 1
  · rw [ite_eq_left h]
    refine Std.ExtTreeMap.getElem?_ofList_of_mem (k := a) (Std.ReflCmp.compare_self) (bootImageList_distinct bank image valid) ?_
    unfold bootImageList
    rw [List.mem_map]
    refine ⟨a.toNat, ?_, ?_⟩
    · rw [List.mem_range'_1]; unfold contains at h; unfold limit at h; omega
    · simp
  · rw [ite_eq_right h]
    refine Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false ?_
    refine Bool.eq_false_iff.2 fun hc => h ?_
    rw [List.contains_iff_mem] at hc
    unfold bootImageList at hc
    simp only [List.map_map, List.mem_map, List.mem_range'_1, Function.comp_def] at hc
    obtain ⟨n, hn, rfl⟩ := hc
    unfold contains
    unfold limit
    have hb : bank.base + bank.size ≤ 2^64 := valid.fits
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

end RamBank

def bootImageList := machine.ram.bootImageList image
def BootImageSpec := machine.ram.BootImageSpec image

theorem bootImageList_distinct :
    (bootImageList image).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
  machine.ram.bootImageList_distinct image bootRam_valid

theorem bootImageList_spec : BootImageSpec image (Std.ExtTreeMap.ofList (bootImageList image) compare) :=
  machine.ram.bootImageList_spec image bootRam_valid

/-- Keep the full RAM map out of definitional equality checks. The
no-wrap proof is needed for the lookup law, not to construct a state. -/
opaque RamBank.sealedImage (bank : RamBank) :
    {m : Mem // bank.Valid → bank.BootImageSpec image m} :=
  ⟨_, bank.bootImageList_spec image⟩

def RamBank.bootImage (bank : RamBank) := (bank.sealedImage image).1

theorem RamBank.bootImage_get? {bank : RamBank} (hb : bank.Valid) (a : PAddr) :
    (bank.bootImage image)[a]? = if bank.contains a 1 then some (image.byte a.toNat) else none :=
  (bank.sealedImage image).2 hb a

def bootImage := machine.ram.bootImage image

theorem bootImage_get? (a : PAddr) :
    (bootImage image)[a]? = if inRam a 1 then some (image.byte a.toNat) else none :=
  RamBank.bootImage_get? image bootRam_valid a

end MachCSL
