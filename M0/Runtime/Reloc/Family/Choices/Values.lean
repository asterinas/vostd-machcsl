import M0.Runtime.Reloc.Family.Choices.Headers

/-! A local check of each count_processors branch. Property headers
determine the status location. MMU and device payloads must stay clear
of every edited slot. Both results of reading status are checked once. -/
namespace M0.Runtime.Reloc.Feature.Choices
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family
open Allocation.Processors

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

structure Same (dt base : File) (i n : Nat) : Prop where
  size : dt.size = base.size
  eq : ∀ j < n, Dtb.byte dt (i+j) = Dtb.byte base (i+j)

namespace Same
variable {dt base : File} {i n : Nat} (a : Same dt base i n)
include a

theorem head (h : 0 < n) : Dtb.byte dt i = Dtb.byte base i := a.eq 0 h

theorem text (k : Nat) (h : k+2 ≤ n) : string dt i k = string base i k := by
  unfold string
  rw [a.size,a.eq k (by omega),a.eq (k+1) (by omega)]
  have same : ((List.range (k+2)).all fun j => decide ((Dtb.byte dt (i+j)).toNat < 128)) =
      ((List.range (k+2)).all fun j => decide ((Dtb.byte base (i+j)).toNat < 128)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq]
    exact ⟨fun f j hj => a.eq j (by omega) ▸ f j hj,fun f j hj => (a.eq j (by omega)).symm ▸ f j hj⟩
  rw [same]

theorem cpu (h : 3 ≤ n) : cpuBytes dt i = cpuBytes base i := by
  rw [cpuBytes,cpuBytes,a.size,a.head (by omega),a.eq 1 (by omega),a.eq 2 (by omega)]

theorem mmu (img : Image) (h : 7 ≤ n) : translated img dt i = translated img base i := by
  have key : equalKey img dt i Usable.noneKey 6 = equalKey img base i Usable.noneKey 6 := by
    apply Bool.eq_iff_iff.mpr
    simp only [equalKey,List.all_eq_true,List.mem_range]
    constructor <;> intro f j hj
    · rw [← a.eq j (by omega)]; exact f j hj
    · rw [a.eq j (by omega)]; exact f j hj
  rw [translated,translated,a.size,key,a.eq 6 (by omega)]

theorem status (h : 5 ≤ n) :
    string dt i 3 = string base i 3 ∧ okay dt i = okay base i ∧
    failedStatus dt i = failedStatus base i := by
  refine ⟨a.text 3 h,?_⟩
  simp only [okay,failedStatus,a.size,a.head (by omega),a.eq 1 (by omega),a.eq 2 (by omega),
    a.eq 3 (by omega),and_self]

end Same

def payload (src : File) (i : Nat) (b : Bool) :=
  let x := paint src i b
  string x i 3 && (okay x i == b) && (b || failedStatus x i)

def facts (img : Image) (base : File) (rs : List Round) (s : Child.Step) :=
  headers rs base s.props (Fdt.word base 36 / 4) &&
  Census.clear rs (s.name base) 4 && cpuName base (s.name base) s.length && cpuKey img &&
  (property img base s.props Usable.mmuKey 8 11).any (fun i =>
    Census.clear rs i 11 && string base i 9 && translated img base i) &&
  (property img base s.props device 11 4).any (fun i =>
    Census.clear rs i 4 && string base i 2 && cpuBytes base i) &&
  (property img base s.props regName 3 4).isSome

def observes (img : Image) (src base : File) (rs : List Round) (s : Child.Step) (i : Nat) :=
  facts img base rs s && (property img base s.props Usable.statusKey 6 5 == some i) &&
    payload src i true && payload src i false

namespace Stable
variable {rs : List Round} {base dt src : File} (a : Stable rs base dt)
    {img : Image} {s : Child.Step} {i : Nat} {b : Bool}
include a

theorem same {i n : Nat} (ok : Census.clear rs i n = true) : Same dt base i n :=
  ⟨a.size,fun j hj => by rw [Dtb.byte,Dtb.byte,a.holes ok j hj]⟩

theorem name (s : Child.Step) : s.name dt = s.name base := by
  rw [Child.Step.name,Child.Step.name,a.hdr 8 (by decide)]

theorem classify (ok : observes img src base rs s i = true)
    (read : Same dt (paint src i b) i 5) :
    acceptsCpu img dt s.props = b ∧ countable img dt s b = true := by
  simp only [observes,facts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,clear⟩,name⟩,key⟩,mm⟩,dev⟩,reg⟩,pos⟩,yes⟩,no⟩ := ok
  have n := a.same clear
  have nm : cpuName dt (s.name dt) s.length = true := by
    rw [a.name,cpuName,n.size,n.cpu (by decide),n.eq 3 (by decide)]
    exact name
  have m : (property img dt s.props Usable.mmuKey 8 11).any
      (fun i => string dt i 9 && translated img dt i) = true := by
    rw [a.prop _ _ _ _ _ hs]
    cases h : property img base s.props Usable.mmuKey 8 11 with
    | none => rw [h] at mm; contradiction
    | some j =>
      rw [h,Option.any_some,Bool.and_eq_true,Bool.and_eq_true] at mm
      have y := a.same mm.1.1
      rw [Option.any_some,y.text 9 (by decide),y.mmu img (by decide),mm.1.2,mm.2]
  have d : (property img dt s.props device 11 4).any
      (fun i => string dt i 2 && cpuBytes dt i) = true := by
    rw [a.prop _ _ _ _ _ hs]
    cases h : property img base s.props device 11 4 with
    | none => rw [h] at dev; contradiction
    | some j =>
      rw [h,Option.any_some,Bool.and_eq_true,Bool.and_eq_true] at dev
      have y := a.same dev.1.1
      rw [Option.any_some,y.text 2 (by decide),y.cpu (by decide),dev.1.2,dev.2]
  have rx := a.prop img regName 3 4 _ hs
  have sx := (a.prop img Usable.statusKey 6 5 _ hs).trans pos
  have h : payload src i b = true := by cases b; exact no; exact yes
  obtain ⟨val,good,bad⟩ := read.status (by decide)
  simp only [payload,Bool.and_eq_true,beq_iff_eq,← val,← good,← bad] at h
  obtain ⟨⟨str,okay⟩,off⟩ := h
  have ac : acceptsCpu img dt s.props = b := by
    simp only [acceptsCpu,sx,Option.any_some,str,okay,m,d,rx,reg,key,Bool.true_and,Bool.and_true]
  refine ⟨ac,?_⟩
  cases b
  · simp only [countable,nm,key,rejectsCpu,sx,Option.any_some,str,Bool.true_and,
      Bool.false_eq_true,ite_false]
    exact off
  · simp [countable,nm,key,ac]

end Stable
end M0.Runtime.Reloc.Feature.Choices
