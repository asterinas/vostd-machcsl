import M0.Certificates.Family.Choices.Headers

/-! A local check of each count_processors branch. Property headers
determine the status location. MMU and device payloads must stay clear
of every edited slot. Both results of reading status are checked once. -/
namespace M0.Runtime.Reloc.Feature.Choices
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family
open Allocation.Processors

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def statusText (dt : File) (i : Nat) :=
  string dt i 5 && (Fdt.propertyText dt i 5).length == 4

structure Same (dt base : File) (i n : Nat) : Prop where
  size : dt.size = base.size
  eq : ∀ j < n, Dtb.byte dt (i+j) = Dtb.byte base (i+j)

namespace Same
variable {dt base : File} {i n : Nat} (a : Same dt base i n)
include a

theorem head (h : 0 < n) : Dtb.byte dt i = Dtb.byte base i := a.eq 0 h

theorem text (k : Nat) (h : k ≤ n) : string dt i k = string base i k := by
  apply Bool.eq_iff_iff.mpr
  simp only [string,a.size,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  exact ⟨fun ⟨size,f⟩ => ⟨size,fun j hj => a.eq j (by omega) ▸ f j hj⟩,
    fun ⟨size,f⟩ => ⟨size,fun j hj => (a.eq j (by omega)).symm ▸ f j hj⟩⟩

theorem trimmed (k : Nat) (h : k ≤ n) : Fdt.propertyText dt i k = Fdt.propertyText base i k :=
  Fdt.propertyText_eq (fun j hj => by rw [← byteNat,← byteNat,a.eq j (by omega)])

theorem cpu (h : 3 ≤ n) : cpuBytes dt i = cpuBytes base i := by
  rw [cpuBytes,cpuBytes,a.size,a.head (by omega),a.eq 1 (by omega),a.eq 2 (by omega)]

theorem key (img : Image) (q : PAddr) (k : Nat) (h : k ≤ n) :
    equalKey img dt i q k = equalKey img base i q k := by
  apply Bool.eq_iff_iff.mpr
  simp only [equalKey,List.all_eq_true,List.mem_range]
  constructor <;> intro f j hj
  · rw [← a.eq j (by omega)]; exact f j hj
  · rw [a.eq j (by omega)]; exact f j hj

theorem different (img : Image) (q : PAddr) (k : Nat) (h : k ≤ n) :
    differentKey img dt i q k = differentKey img base i q k := by
  apply Bool.eq_iff_iff.mpr
  simp only [differentKey,List.any_eq_true,List.mem_range]
  constructor <;> rintro ⟨j,hj,test⟩ <;> refine ⟨j,hj,?_⟩
  · rw [← a.eq j (by omega),← a.key img q j (by omega)]
    exact test
  rw [a.eq j (by omega),a.key img q j (by omega)]
  exact test

theorem mmu (img : Image) (k : Nat) (h : k ≤ n) : mmuAt img dt i k = mmuAt img base i k := by
  unfold mmuAt
  split
  · rw [a.key _ _ 10 (by omega),a.different _ _ 10 (by omega)]
  rfl

theorem kind (img : Image) (k : Nat) (h : k ≤ n) :
    deviceAt img dt i k = deviceAt img base i k := by
  unfold deviceAt
  split
  · rw [a.cpu (by omega),a.different _ _ 3 (by omega)]
  rfl

theorem status (h : 5 ≤ n) :
    statusText dt i = statusText base i ∧ okay dt i = okay base i ∧
    failedStatus dt i = failedStatus base i := by
  refine ⟨by rw [statusText,statusText,a.text 5 h,a.trimmed 5 h],?_⟩
  simp only [okay,failedStatus,a.size,a.head (by omega),a.eq 1 (by omega),a.eq 2 (by omega),
    a.eq 3 (by omega),and_self]

end Same

def payload (src : File) (i : Nat) (b : Bool) :=
  let x := paint src i b
  statusText x i && (okay x i == b) && (b || failedStatus x i)

def textSafe (img : Image) (base : File) (mask : Mask) (j : Nat) (key : PAddr) (width : Nat)
    (check : Nat → Nat → Option Bool) :=
  inspectText img base j key width false check == some true &&
    (findKey img base key width j (Fdt.word base 36 / 4)).any fun pos =>
      avoids mask (Isa.dataPos base pos) (Node.Property.count base pos)

def facts (img : Image) (base : File) (mask : Mask) (s : Child.Step) :=
  headers mask base s.props (Fdt.word base 36 / 4) &&
  avoids mask (s.name base) 4 && cpuName base (s.name base) s.length && cpuKey img &&
  textSafe img base mask s.props Usable.mmuKey 8 (mmuAt img base) &&
  textSafe img base mask s.props device 11 (deviceAt img base) &&
  ((property img base s.props regName 3 4).isSome || (property img base s.props regName 3 8).isSome)

def observes (img : Image) (src base : File) (mask : Mask) (s : Child.Step) (i : Nat) :=
  facts img base mask s && (property img base s.props Usable.statusKey 6 5 == some i) &&
    payload src i true && payload src i false

namespace Stable
variable {mask : Mask} {base dt src : File} (a : Stable mask base dt)
    {img : Image} {s : Child.Step} {i : Nat} {b : Bool}
include a

theorem same {i n : Nat} (ok : avoids mask i n = true) : Same dt base i n :=
  ⟨a.size,fun j hj => by rw [Dtb.byte,Dtb.byte,a.holes ok j hj]⟩

theorem name (s : Child.Step) : s.name dt = s.name base := by
  rw [Child.Step.name,Child.Step.name,a.hdr 8 (by decide)]

theorem inspect_eq {j : Nat} (hs : headers mask base j (Fdt.word base 36 / 4) = true)
    (key : PAddr) (width : Nat) (absent : Bool) (check : File → Nat → Nat → Option Bool)
    (clear : ∀ pos, findKey img base key width j (Fdt.word base 36 / 4) = some pos →
      avoids mask (Isa.dataPos base pos) (Node.Property.count base pos) = true)
    (same : ∀ i n, Same dt base i n → ∀ k ≤ n, check dt i k = check base i k) :
    inspectText img dt j key width absent (check dt) =
      inspectText img base j key width absent (check base) := by
  obtain ⟨eq,counts⟩ := a.seek img key width j _ hs
  rw [inspectText,inspectText,a.hdr 36 (by decide),eq]
  cases found : seekKey img base key width j (Fdt.word base 36 / 4) with
  | none => rfl
  | some opt =>
    cases opt with
    | none => rfl
    | some pos =>
      have read := a.same (clear pos (findKey_iff.mpr found))
      have addr : Isa.dataPos dt pos = Isa.dataPos base pos := by
        rw [Isa.dataPos,Isa.dataPos,a.hdr 8 (by decide)]
      simp only [addr,counts _ found]
      rw [read.text _ (Nat.le_refl _),read.trimmed _ (Nat.le_refl _),
        same _ _ read _ (Fdt.propertyText_length _ _ _)]

theorem name_eq (clear : avoids mask (s.name base) 4 = true) :
    cpuName dt (s.name dt) s.length = cpuName base (s.name base) s.length := by
  have n := a.same clear
  rw [a.name,cpuName,cpuName,n.size,n.cpu (by decide),n.eq 3 (by decide)]

theorem observed {j : Nat} (hs : headers mask base j (Fdt.word base 36 / 4) = true)
    (key : PAddr) (width : Nat) (check : File → Nat → Nat → Option Bool)
    (ok : textSafe img base mask j key width (check base) = true)
    (same : ∀ i n, Same dt base i n → ∀ k ≤ n, check dt i k = check base i k) :
    inspectText img dt j key width false (check dt) = some true := by
  obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pos,hit,clear⟩ := (Option.any_eq_true _ _).mp rest
  refine (a.inspect_eq hs key width false check ?_ same).trans (beq_iff_eq.mp yes)
  intro i found
  cases Option.some.inj (hit.symm.trans found)
  exact clear

omit a in
theorem statusFrom {j : Nat} (prop : property img dt j Usable.statusKey 6 5 = some i)
    (str : statusText dt i = true) (status : okay dt i = b) :
    status? img dt j = some b := by
  obtain ⟨pos,hit,check⟩ := Option.bind_eq_some_iff.mp prop
  dsimp only at check
  split at check
  case isFalse => cases check
  rename_i valid
  cases check
  rw [status?,inspectText,findKey_iff.mp hit]
  obtain ⟨text,size⟩ := Bool.and_eq_true_iff.mp str
  simp only [valid.1,text,beq_iff_eq.mp size,statusAt,status]
  rfl

theorem classify (ok : observes img src base mask s i = true)
    (read : Same dt (paint src i b) i 5) :
    acceptsCpu img dt s.props = b ∧ countable img dt s b = true := by
  simp only [observes,facts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,clear⟩,name⟩,key⟩,mm⟩,dev⟩,reg⟩,pos⟩,yes⟩,no⟩ := ok
  have nm := (a.name_eq (s := s) clear).trans name
  have m : mmu? img dt s.props = some true :=
    a.observed hs Usable.mmuKey 8 (mmuAt img) mm (fun _ _ read => read.mmu img)
  have d : device? img dt s.props = some true :=
    a.observed hs device 11 (deviceAt img) dev (fun _ _ read => read.kind img)
  have rx := a.prop img regName 3 4 _ hs
  have wide := a.prop img regName 3 8 _ hs
  have sx := (a.prop img Usable.statusKey 6 5 _ hs).trans pos
  have h : payload src i b = true := by cases b; exact no; exact yes
  obtain ⟨val,good,bad⟩ := read.status (by decide)
  simp only [payload,Bool.and_eq_true,beq_iff_eq,← val,← good,← bad] at h
  obtain ⟨⟨str,okStatus⟩,_⟩ := h
  have checked := statusFrom sx str okStatus
  have ac : acceptsCpu img dt s.props = b := by
    cases b <;> simp [acceptsCpu,checked,m,d,rx,wide,reg,key]
  refine ⟨ac,?_⟩
  cases b
  · simp [countable,nm,key,rejectsCpu,checked]
  · simp [countable,nm,key,ac]

end Stable
end M0.Runtime.Reloc.Feature.Choices
