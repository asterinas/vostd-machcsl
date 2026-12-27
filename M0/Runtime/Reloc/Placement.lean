import M0.Runtime.Reloc.Launch

/-! Exact DTB placements for the six-region boot path. The AP table
and its copies use the low pool. The contiguous metadata allocation
can use the remaining low pool or either high span around the DTB.
The DTB must also fit in the bootstrap linear map. -/

namespace M0.Runtime.DtbPlacement
open MachCSL M0.Regions.Normalize Geometry

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

structure Range where
  first : Nat
  last : Nat
  /-- Both endpoints are usable. Addresses strictly between them are excluded. -/
  gap : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

def Range.contains (r : Range) (pa : PAddr) : Prop :=
  let inside := pa.toNat % 4096 = 0 ∧ r.first ≤ pa.toNat ∧ pa.toNat ≤ r.last
  match r.gap with
  | none => inside
  | some (a,b) => inside ∧ (pa.toNat ≤ a ∨ b ≤ pa.toNat)

instance (r : Range) (pa : PAddr) : Decidable (r.contains pa) := by
  unfold Range.contains
  cases r.gap <;> infer_instance

def elfEnd : List Segment → Nat
  | [] => 0
  | s::xs => max (s.pa+s.memsz) (elfEnd xs)

theorem elfEnd_le {xs : List Segment} {q : Nat} :
    elfEnd xs ≤ q ↔ ∀ s ∈ xs, s.pa+s.memsz ≤ q := by
  induction xs with
  | nil => simp [elfEnd]
  | cons s xs ih => simp [elfEnd,Nat.max_le,ih]

def arenaEnd (n : Nat) := imageEnd + apBytes n

def metadataEnd (ram : RamBank) (n : Nat) :=
  arenaEnd n + FrameMeta.bytesFor ram

/-- Earliest DTB address that leaves a contiguous descriptor array
before it, first trying the low pool and then the high pool. -/
def afterArray (ram : RamBank) (n : Nat) :=
  if metadataEnd ram n ≤ 2^32 then metadataEnd ram n else 2^32 + FrameMeta.bytesFor ram

/-- Latest DTB address that leaves enough high memory after the blob.
Zero indicates that no positive address can meet this condition. -/
def beforeArray (ram : RamBank) (bytes : Nat) :=
  if 2^32 + FrameMeta.bytesFor ram ≤ ram.limit then
    ram.limit - FrameMeta.bytesFor ram - RegionLayout.pageBytes bytes
  else 0

/-- The middle candidate must strictly beat the first span and may tie
the last. The half-sum is the minimum address for the second comparison. -/
def selectionStart (ram : RamBank) (bytes : Nat) :=
  max (imageEnd + (imageStart - ram.base) + 1)
    ((min ram.limit (2^32) + imageEnd - RegionLayout.pageBytes bytes + 1) / 2)

private def down (a : Nat) := a/4096*4096
private def up (a : Nat) := (a+4095)/4096*4096

/-- Intersect the enclosing page interval with the union of two
half-lines. Keep a gap only when it excludes at least one page. -/
private def clip (lo hi left right : Nat) : Range :=
  if left < lo then ⟨max lo right,hi,none⟩
  else if hi < right then ⟨lo,min hi left,none⟩
  else if right ≤ left + 4096 then ⟨lo,hi,none⟩
  else ⟨lo,hi,some (left,right)⟩

private theorem clip_iff {lo hi left right : Nat} {q : PAddr} (page : left % 4096 = 0) :
    (clip lo hi left right).contains q ↔
    q.toNat % 4096 = 0 ∧ lo ≤ q.toNat ∧ q.toNat ≤ hi ∧ (q.toNat ≤ left ∨ right ≤ q.toNat) := by
  unfold clip
  repeat' split
  all_goals simp [Range.contains]; omega

def lowStart (ram : RamBank) (n bytes : Nat) :=
  max (arenaEnd n) (selectionStart ram bytes)

/-- Placement depends on the number of enabled harts, independent of
their identifiers and the contents of the DTB. -/
def boundsFor (img : Image) (bytes : Nat) (ram : RamBank) (n fw : Nat) : Range :=
  let low := lowStart ram n bytes
  let required := max (max (elfEnd img.segments) (ram.base + fw + 1)) low
  let last := min (ram.limit - bytes - 4096) (2^39 - bytes)
  if low ≤ 2^32 then
    clip (up required) (down last) (down (beforeArray ram bytes)) (up (afterArray ram n))
  else ⟨4096,0,none⟩

def bounds (img : Image) (dt : File) (r : Resources) (fw : Nat) : Range :=
  boundsFor img dt.size r.ram r.ids.length fw

/-- Endpoints are page addresses. An optional gap excludes at least
one page and leaves its two boundary pages available. -/
def Range.aligned (r : Range) : Prop :=
  r.first % 4096 = 0 ∧ r.last % 4096 = 0 ∧
    ∀ a b, r.gap = some (a,b) →
      r.first ≤ a ∧ a % 4096 = 0 ∧ a+4096 < b ∧ b % 4096 = 0 ∧ b ≤ r.last

private theorem clip_aligned (lo hi left right : Nat) :
    (clip (up lo) (down hi) (down left) (up right)).aligned := by
  unfold clip
  repeat' split
  all_goals simp [Range.aligned,up,down] at * <;> omega

theorem bounds_aligned (img : Image) (dt : File) (r : Resources) (fw : Nat) :
    (bounds img dt r fw).aligned := by
  simp only [bounds,boundsFor]
  split
  · exact clip_aligned ..
  simp [Range.aligned]

theorem selection_iff {b : BootConfig} (valid : b.Valid) (before : b.ram.base < imageStart) :
    forSelection b ≤ b.ram.size ↔ selectionStart b.ram b.dtbBytes ≤ min b.dtbStart (2^32) := by
  have endAfter : imageStart ≤ imageEnd := by decide +kernel
  have h := valid.room
  unfold forSelection reserved selectionStart BootConfig.dtbStart RamBank.limit
  rw [Nat.max_le]
  omega

private theorem before_iff {ram : RamBank} {q bytes : Nat}
    (pos : 0 < q) (size : 0 < FrameMeta.bytesFor ram) :
    FrameMeta.bytesFor ram ≤ ram.limit - max (q + RegionLayout.pageBytes bytes) (2^32) ↔
      q ≤ beforeArray ram bytes := by
  unfold beforeArray
  split <;> omega

private theorem after_iff {ram : RamBank} {q n : Nat}
    (size : 0 < FrameMeta.bytesFor ram) :
    metadataEnd ram n ≤ min q (2^32) ∨ FrameMeta.bytesFor ram ≤ q - 2^32 ↔
      afterArray ram n ≤ q := by
  unfold afterArray metadataEnd
  split <;> omega

theorem metadata_iff {b : BootConfig} (valid : b.Valid) (before : b.ram.base < imageStart) :
    forMetadata b ≤ b.ram.size ↔ arenaEnd b.harts ≤ min b.dtbStart (2^32) ∧
      (b.dtbStart ≤ beforeArray b.ram b.dtbBytes ∨ afterArray b.ram b.harts ≤ b.dtbStart) := by
  have pos : 0 < b.dtbStart := by
    have h := valid.room
    unfold BootConfig.dtbStart RamBank.limit
    omega
  have size : 0 < FrameMeta.bytesFor b.ram := Nat.mul_pos (FrameMeta.countBounds valid).1 (by decide)
  have arena : metaStart b = arenaEnd b.harts := by
    rw [arenaEnd,apBytes_eq,metaStart,copyStart,copiesStart,← Nat.add_assoc imageEnd]
    rfl
  rw [← room_iff valid before, Runtime.room,lowRoom,highRoom,arena]
  change (_ ∧ (metadataEnd b.ram b.harts ≤ min b.dtbStart (2^32) ∨
      FrameMeta.bytesFor b.ram ≤ max (b.dtbStart - 2^32)
        (b.ram.limit - max (b.dtbStart + RegionLayout.pageBytes b.dtbBytes) (2^32)))) ↔ _
  have either (x y z : Nat) : x ≤ max y z ↔ x ≤ y ∨ x ≤ z := by omega
  rw [either,← or_assoc,after_iff size,before_iff pos size,or_comm]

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
    lowStart i.resources.ram i.resources.ids.length dt.size ≤ min pa.toNat (2^32) ∧
    (pa.toNat ≤ beforeArray i.resources.ram dt.size ∨
      afterArray i.resources.ram i.resources.ids.length ≤ pa.toNat) ∧
    pa.toNat + dt.size ≤ 2^39 ∧ pa.toNat + dt.size + 4096 ≤ i.resources.ram.limit := by
  have valid : i.config.Valid := i.supported.valid
  have pos : i.config.dtbStart = pa.toNat := valid.dtb_toNat.symm.trans (congrArg BitVec.toNat i.address)
  have cap : minimum i.config ≤ i.config.ram.size ↔
      lowStart i.config.ram i.config.harts i.config.dtbBytes ≤ min pa.toNat (2^32) ∧
      (pa.toNat ≤ beforeArray i.config.ram i.config.dtbBytes ∨
        afterArray i.config.ram i.config.harts ≤ pa.toNat) ∧
      pa.toNat + i.config.dtbBytes ≤ 2^39 := by
    rw [minimum_iff,metadata_iff valid before,selection_iff valid before,pos,lowStart,Nat.max_le]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
  have eq := valid.reserved.2.1
  rw [i.address] at eq
  change Suitable i.config ↔ _ ∧ _ ∧ _ ∧ pa.toNat + i.config.dtbBytes + 4096 ≤ i.config.ram.limit
  constructor
  · intro h
    obtain ⟨space,descriptors,mapped⟩ := cap.mp h.capacity
    exact ⟨space,descriptors,mapped,by have := h.after; omega⟩
  rintro ⟨space,descriptors,mapped,hi⟩
  exact ⟨before,by omega,cap.mpr ⟨space,descriptors,mapped⟩⟩

variable {r : Resources}

theorem contains_iff :
    (bounds img dt r fw).contains q ↔
      q.toNat % 4096 = 0 ∧ elfEnd img.segments ≤ q.toNat ∧
      r.ram.base + fw < q.toNat ∧
      lowStart r.ram r.ids.length dt.size ≤ min q.toNat (2^32) ∧
      (q.toNat ≤ beforeArray r.ram dt.size ∨ afterArray r.ram r.ids.length ≤ q.toNat) ∧
      q.toNat + dt.size ≤ 2^39 ∧ q.toNat + dt.size + 4096 ≤ r.ram.limit := by
  simp only [bounds,boundsFor]
  generalize elfEnd img.segments = e
  generalize lowStart r.ram r.ids.length dt.size = d
  generalize beforeArray r.ram dt.size = left
  generalize afterArray r.ram r.ids.length = right
  split
  · rw [clip_iff (by unfold down; omega)]
    unfold up down
    omega
  simp only [Range.contains]
  omega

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
  obtain ⟨room,descriptors,mapped,hi⟩ := (suitable_iff i h.before).mp h
  refine contains_iff.mpr ⟨aligned i,elfEnd_le.mpr ?_,floor,room,descriptors,mapped,hi⟩
  intro s hs
  have f := List.all_eq_true.mp fits s hs
  rw [← i.address]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp f).2

theorem relocated (i : Input m dt pa fw) (fits : img.fits i.config = true)
    (before : i.config.ram.base < imageStart) (valid : (bounds img dt i.resources fw).contains q) :
    ∃ j : Input m dt q fw, j.resources = i.resources ∧ img.fits j.config = true ∧ Suitable j.config := by
  obtain ⟨page,endp,floor,room,descriptors,mapped,hi⟩ := contains_iff.mp valid
  let j := move i q page floor hi
  refine ⟨j,rfl,?_,(suitable_iff j before).mpr ⟨room,descriptors,mapped,hi⟩⟩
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

/-- Every valid address uses the same file certificate.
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
