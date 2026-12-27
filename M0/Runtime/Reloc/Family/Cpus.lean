import M0.Runtime.Reloc.Family.Suffix

/-! A one-time check places CPU property walks and the terminal token
after the RAM tuple. Both the enabled and failed status paths transfer. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Allocation.Processors

def positions (src : File) : List Child.Item → Nat → Bool
  | [], pos => decide (finish src ≤ Fdt.word src 8 + pos)
  | x :: xs, _ => decide (finish src ≤ x.step.name src) && positions src xs x.step.stop

def cpuLayout (src : File) (q : Child.Schedule) : Bool :=
  decide ((bank src).outside (Fdt.word src 8) 4) &&
    decide (finish src ≤ Fdt.word src 12) && positions src q.items q.start

namespace Layout
variable {src dt : File} (a : Layout src dt)
include a

theorem string_eq {i : Nat} (hi : finish src ≤ i) (n : Nat) :
    string dt i n = string src i n := by
  simp only [string,a.size,a.tailAdd hi]

theorem cpu_eq {i : Nat} (hi : finish src ≤ i) : cpuBytes dt i = cpuBytes src i := by
  simp only [cpuBytes,a.size,a.tailByte hi,a.tailAdd hi]

variable (hs : finish src ≤ Fdt.word src 12)
include hs

theorem accepts (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    acceptsCpu img dt j = acceptsCpu img src j := by
  rw [acceptsCpu,acceptsCpu,
    a.any hs img hj Usable.statusKey 6 5 (fun f i => string f i 3 && okay f i) (by
      intro i hi
      simp only [a.string_eq hi,okay,a.size,a.tailByte hi,a.tailAdd hi]),
    a.any hs img hj Usable.mmuKey 8 11 (fun f i => string f i 9 && translated img f i) (by
      intro i hi
      simp only [a.string_eq hi,translated,a.size,a.equalKey hi,a.tailAdd hi]),
    a.any hs img hj device 11 4 (fun f i => string f i 2 && cpuBytes f i) (by
      intro i hi
      rw [a.string_eq hi,a.cpu_eq hi]),
    a.prop hs img hj regName]

theorem rejects (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    rejectsCpu img dt j = rejectsCpu img src j := by
  exact a.any hs img hj Usable.statusKey 6 5 (fun f i => string f i 3 && failedStatus f i) (by
    intro i hi
    simp only [a.string_eq hi,failedStatus,a.size,a.tailByte hi,a.tailAdd hi])

theorem kind (img : Image) (s : Child.Step) (first : Bool) (k : Child.Kind)
    (hi : finish src ≤ s.name src) :
    k.matchesFile img dt first s = k.matchesFile img src first s := by
  cases k with
  | topology => rw [Child.Kind.matchesFile,Child.Kind.matchesFile,a.name,a.cstr hi]
  | cpu ok =>
    have props : finish src ≤ Fdt.word src 8 + s.props := by
      unfold Child.Step.name at hi
      unfold Child.Step.props
      omega
    simp only [Child.Kind.matchesFile,countable,cpuName,a.name,a.size,a.cpu_eq hi,a.tailAdd hi,
      a.accepts hs img props,a.rejects hs img props]

theorem items_eq (img : Image) (p n : Nat) (xs : List Child.Item) (first : Bool) (pos k : Nat)
    (ok : positions src xs pos = true) :
    items img dt p n xs first pos k = items img src p n xs first pos k := by
  induction xs generalizing first pos k with
  | nil =>
    rw [positions,decide_eq_true_eq] at ok
    rw [items,items,a.hdr 36 (by decide),a.token ok]
  | cons x xs ih =>
    rw [positions,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [items,items,a.kind hs img _ _ _ ok.1,ih _ _ _ ok.2]

omit hs in
theorem metadata_eq (img : Image) {q : Child.Schedule} (n : Nat)
    (ok : cpuLayout src q = true) : metadata img dt q n = metadata img src q n := by
  simp only [cpuLayout,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [metadata,metadata,a.hdr 8 (by decide),a.word _ ok.1.1,
    a.items_eq ok.1.2 img _ _ _ _ _ _ ok.2]

end Layout
end M0.Runtime.Reloc.Family
