import M0.Runtime.Reloc.Launch

/-! Turn the conditions on the two gaps around the DTB into an exact
interval of physical addresses. Endpoints include the first and last
acceptable page. The lower bound also covers the ELF, AP copies, and
frame descriptor allocation below 4 GiB. That capacity condition
already places the entire DTB inside the bootstrap linear map. -/

namespace M0.Runtime.DtbPlacement
open MachCSL M0.Regions.Normalize Geometry

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

structure Range where
  first : Nat
  last : Nat
  deriving Repr, DecidableEq

def Range.contains (r : Range) (pa : PAddr) : Prop :=
  pa.toNat % 4096 = 0 ∧ r.first ≤ pa.toNat ∧ pa.toNat ≤ r.last

instance (r : Range) (pa : PAddr) : Decidable (r.contains pa) := by
  unfold Range.contains
  infer_instance

def elfEnd : List Segment → Nat
  | [] => 0
  | s::xs => max (s.pa+s.memsz) (elfEnd xs)

theorem elfEnd_le {xs : List Segment} {q : Nat} :
    elfEnd xs ≤ q ↔ ∀ s ∈ xs, s.pa+s.memsz ≤ q := by
  induction xs with
  | nil => simp [elfEnd]
  | cons s xs ih => simp [elfEnd,Nat.max_le,ih]

def metadataEnd (ram : RamBank) (n : Nat) :=
  imageEnd + apBytes n + FrameMeta.bytesFor ram

/-- The middle candidate must strictly beat the first span and may tie
the last. The half-sum is the minimum address for the second comparison. -/
def selectionStart (ram : RamBank) (bytes : Nat) :=
  max (imageEnd + (imageStart - ram.base) + 1)
    ((min ram.limit (2^32) + imageEnd - RegionLayout.pageBytes bytes + 1) / 2)

def bounds (img : Image) (dt : File) (r : Resources) (fw : Nat) : Range :=
  let low := max (metadataEnd r.ram r.ids.length) (selectionStart r.ram dt.size)
  let required := max (max (elfEnd img.segments) (r.ram.base + fw + 1)) low
  let last := r.ram.limit - dt.size - 4096
  if low ≤ 2^32 then
    ⟨(required+4095)/4096*4096,last/4096*4096⟩
  else ⟨4096,0⟩

theorem selection_iff {b : BootConfig} (valid : b.Valid) (before : b.ram.base < imageStart) :
    forSelection b ≤ b.ram.size ↔ selectionStart b.ram b.dtbBytes ≤ min b.dtbStart (2^32) := by
  have endAfter : imageStart ≤ imageEnd := by decide +kernel
  have h := valid.room
  unfold forSelection reserved selectionStart BootConfig.dtbStart RamBank.limit
  rw [Nat.max_le]
  omega

theorem metadata_iff {b : BootConfig} (valid : b.Valid) (before : b.ram.base < imageStart) :
    forMetadata b ≤ b.ram.size ↔ metadataEnd b.ram b.harts ≤ min b.dtbStart (2^32) := by
  rw [← room_iff valid before]
  unfold Runtime.room metadataEnd
  rw [apBytes_eq,metaStart,copyStart,copiesStart,← Nat.add_assoc imageEnd]
  rfl

variable {dt : File} {pa q : PAddr} {fw : Nat} {m : MachineConfig} {img : Image}

theorem aligned (i : Input m dt pa fw) : pa.toNat % 4096 = 0 := by
  have h : i.config.Valid := i.supported.valid
  have eq := h.reserved.2.1
  rw [i.address] at eq
  have := h.aligned
  have := h.basePage
  have := h.sizePage
  unfold RamBank.limit at eq
  omega

theorem suitable_iff (i : Input m dt pa fw) (before : i.config.ram.base < imageStart) :
    Suitable i.config ↔
    max (metadataEnd i.resources.ram i.resources.ids.length)
      (selectionStart i.resources.ram dt.size) ≤ min pa.toNat (2^32) ∧
      pa.toNat + dt.size + 4096 ≤ i.resources.ram.limit := by
  have valid : i.config.Valid := i.supported.valid
  have pos : i.config.dtbStart = pa.toNat := valid.dtb_toNat.symm.trans (congrArg BitVec.toNat i.address)
  have cap : minimum i.config ≤ i.config.ram.size ↔
      max (metadataEnd i.config.ram i.config.harts) (selectionStart i.config.ram i.config.dtbBytes)
        ≤ min pa.toNat (2^32) := by
    rw [minimum,Nat.max_le,Nat.max_le,metadata_iff valid before,selection_iff valid before,pos]
  have eq := valid.reserved.2.1
  rw [i.address] at eq
  change Suitable i.config ↔ _ ∧ pa.toNat + i.config.dtbBytes + 4096 ≤ i.config.ram.limit
  constructor
  · intro h
    exact ⟨cap.mp h.capacity,by have := h.after; omega⟩
  rintro ⟨size,space⟩
  exact ⟨before,by omega,cap.mpr size⟩

variable {r : Resources}

theorem contains_iff :
    (bounds img dt r fw).contains q ↔
      q.toNat % 4096 = 0 ∧ elfEnd img.segments ≤ q.toNat ∧
      r.ram.base + fw < q.toNat ∧
      max (metadataEnd r.ram r.ids.length) (selectionStart r.ram dt.size) ≤ min q.toNat (2^32) ∧
      q.toNat + dt.size + 4096 ≤ r.ram.limit := by
  simp only [bounds]
  generalize elfEnd img.segments = e
  generalize max (metadataEnd r.ram r.ids.length) (selectionStart r.ram dt.size) = d
  split <;> simp only [Range.contains] <;> omega

def move (i : Input m dt pa fw) (q : PAddr) (page : q.toNat % 4096 = 0)
    (lo : i.resources.ram.base + fw < q.toNat)
    (hi : q.toNat + dt.size + 4096 ≤ i.resources.ram.limit) : Input m dt q fw where
  resources := i.resources
  decoded := i.decoded
  placement := by omega
  distinct := i.distinct
  present := i.present
  supported := by
    obtain ⟨v,cores,bank⟩ := i.supported
    refine ⟨⟨v.hartsPos,v.basePage,v.sizePage,v.top,?_,?_,v.header,?_⟩,cores,bank⟩
    · change fw + (i.resources.ram.limit - q.toNat) < i.resources.ram.size
      unfold RamBank.limit at hi ⊢
      omega
    · have first : i.resources.ram.base % 4096 = 0 := v.basePage
      have size : i.resources.ram.size % 4096 = 0 := v.sizePage
      change (i.resources.ram.limit - q.toNat) % 4096 = 0
      unfold RamBank.limit
      omega
    change dt.size ≤ i.resources.ram.limit - q.toNat
    omega

theorem contains (i : Input m dt pa fw) (fits : img.fits i.config = true)
    (h : Suitable i.config) :
    (bounds img dt i.resources fw).contains pa := by
  have floor : i.config.kernelFloor < pa.toNat := by
    have h : i.config.kernelFloor < i.config.dtb.toNat := i.supported.valid.reserved.1
    rwa [i.address] at h
  obtain ⟨room,hi⟩ := (suitable_iff i h.before).mp h
  refine contains_iff.mpr ⟨aligned i,elfEnd_le.mpr ?_,floor,room,hi⟩
  intro s hs
  have f := List.all_eq_true.mp fits s hs
  rw [← i.address]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp f).2

theorem relocated (i : Input m dt pa fw) (fits : img.fits i.config = true)
    (before : i.config.ram.base < imageStart) (valid : (bounds img dt i.resources fw).contains q) :
    ∃ j : Input m dt q fw, j.resources = i.resources ∧ img.fits j.config = true ∧ Suitable j.config := by
  obtain ⟨page,endp,floor,room,hi⟩ := contains_iff.mp valid
  let j := move i q page floor hi
  refine ⟨j,rfl,?_,(suitable_iff j before).mpr ⟨room,hi⟩⟩
  apply List.all_eq_true.mpr
  intro s hs
  have old := List.all_eq_true.mp fits s hs
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp old).1,decide_eq_true ?_⟩
  rw [j.address]
  exact elfEnd_le.mp endp s hs

/-- For one fixed input board, ELF, DTB and firmware reservation, this
is the entire set of acceptable supervisor handoff addresses. The same
range works for every enabled boot hart. -/
theorem deviceFits_at (i : Input m dt pa fw) (k : Fin i.config.harts)
    (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (before : i.config.ram.base < imageStart) :
    deviceFits m img dt q fw (i.hart k).val i.config.harts = true ↔
      (bounds img dt i.resources fw).contains q := by
  rw [deviceFits_iff]
  constructor
  · rintro ⟨s,loaded,_,suitable,_⟩
    have eq := Option.some.inj (s.input.decoded.symm.trans i.decoded)
    rw [← eq]
    exact contains s.input loaded suitable
  intro valid
  obtain ⟨⟨r,decoded,lt,nd,pr,sup⟩,eq,loaded,suitable⟩ := relocated i fits before valid
  change r = i.resources at eq
  subst r
  exact ⟨⟨⟨_,decoded,lt,nd,pr,sup⟩,k,rfl⟩,loaded,reserved,suitable,rfl⟩

open Metadata Iris

variable [platform : Board] [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (i : Input machine dt pa fw) (k : Fin i.config.harts)

/-- Every address in the interval admits the same file certificate.
The witness contains the selected hart and the postcondition at the
formatting call, including the per-iteration copy relation. -/
theorem supervisorAt (c : Reloc.Certificate img dt i.config.harts) (linked : Linked img)
    (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (before : i.config.ram.base < imageStart)
    (placement : (bounds img dt i.resources fw).contains q) :
    ∃ (s : Selection machine dt q fw (i.hart k).val) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.supervisorTo s.index img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromCertifiedDevice c linked ((deviceFits_at i k fits reserved before).mpr placement)

/-- Reset also requires the firmware to encode the new address and
the selected hardware hart in its instruction words. -/
theorem bootAt (c : Reloc.Certificate img dt i.config.harts) (linked : Linked img)
    (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (before : i.config.ram.base < imageStart)
    (a : Reset.Args) (hart : a.hid.toNat = (i.hart k).val)
    (placement : (bounds img dt i.resources fw).contains a.blob)
    (prog : a.fits Reset.pc a.program = true) (handler : a.fits Reset.vector Sbi.fallbackWords = true) :
    ∃ (s : Selection machine dt a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.bootTo s.index a img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap := by
  apply fromCertifiedStub c linked
  rw [stubFits,Bool.and_eq_true,Bool.and_eq_true,hart]
  exact ⟨⟨prog,handler⟩,(deviceFits_at i k fits reserved before).mpr placement⟩

end M0.Runtime.DtbPlacement
