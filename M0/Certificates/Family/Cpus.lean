import M0.Certificates.Family.Suffix

/-! A one-time check places CPU property walks and the terminal token
after the RAM tuple. Both the enabled and failed status paths transfer. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Allocation.Processors

def positions (src : File) : List Child.Item → Nat → Bool
  | [], pos => decide (finish src ≤ Fdt.word src 8 + pos)
  | x :: xs, _ => decide (finish src ≤ Classify.base (x.step.name src)) && positions src xs x.step.stop

def cpuLayout (src : File) (q : Child.Schedule) : Bool :=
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

theorem inspect (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j)
    (q : PAddr) (n : Nat) (missing : Bool) (check : File → Nat → Nat → Option Bool)
    (same : ∀ i, finish src ≤ i → ∀ k, check dt i k = check src i k) :
    inspectText img dt j q n missing (check dt) = inspectText img src j q n missing (check src) := by
  rw [inspectText,inspectText,a.hdr 36 (by decide),a.seek hs _ _ _ _ _ hj]
  cases eq : seekKey img src q n j (Fdt.word src 36 / 4) with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some pos =>
      have bound := lower (findKey_iff.mpr eq)
      have hi : finish src ≤ Fdt.word src 8 + (pos+12) := by omega
      have text (len : Nat) := Fdt.propertyText_eq (pos := Fdt.word src 8 + (pos+12)) (n := len)
        (fun j _ => a.byte _ (.inr (Nat.le_trans hi (Nat.le_add_right _ j))))
      simp only [Isa.dataPos,a.hdr 8 (by decide),a.count (j := pos) (by omega),
        a.string_eq hi,text,same _ hi]
      rfl

theorem cpuStatus (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    status? img dt j = status? img src j := by
  apply a.inspect hs img hj Usable.statusKey 6 true (fun f p n => some (statusAt f p n))
  intro i hi k
  simp only [statusAt,okay,shortOkay,a.size,a.tailByte hi,a.tailAdd hi]

theorem mmu (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    mmu? img dt j = mmu? img src j := by
  apply a.inspect hs img hj Usable.mmuKey 8 false (mmuAt img)
  intro i hi k
  simp only [mmuAt,differentKey,a.equalKey hi,a.tailAdd hi]
  rfl

theorem deviceType (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    device? img dt j = device? img src j := by
  apply a.inspect hs img hj device 11 false (deviceAt img)
  intro i hi k
  simp only [deviceAt,differentKey,a.cpu_eq hi,a.equalKey hi,a.tailAdd hi]
  rfl

theorem accepts (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    acceptsCpu img dt j = acceptsCpu img src j := by
  rw [acceptsCpu,acceptsCpu,a.cpuStatus hs img hj,a.mmu hs img hj,
    a.prop hs img hj regName,a.prop hs img hj regName,a.deviceType hs img hj]

theorem rejects (img : Image) {j : Nat} (hj : finish src ≤ Fdt.word src 8 + j) :
    rejectsCpu img dt j = rejectsCpu img src j := by
  rw [rejectsCpu,rejectsCpu,a.cpuStatus hs img hj,a.mmu hs img hj,ignoredCpu,ignoredCpu,
    a.deviceType hs img hj,absentKey,absentKey,a.hdr 36 (by decide),a.seek hs _ _ _ _ _ hj]

theorem kind (img : Image) (s : Child.Step) (first : Bool) (k : Child.Kind)
    (start : finish src ≤ Classify.base (s.name src)) :
    k.matchesFile img dt first s = k.matchesFile img src first s := by
  have hi : finish src ≤ s.name src := Nat.le_trans start (Nat.sub_le ..)
  have eq (cpu : Bool) := Classify.check_eq (img := img) (pos := s.name src)
    (len := s.length) (cpu := cpu) a.size
    (fun j _ => a.byte _ (.inr (Nat.le_trans start (Nat.le_add_right _ j))))
  cases k with
  | topology =>
    simp only [Child.Kind.matchesFile,a.name,Classify.topology,Classify.short,a.cstr hi,eq]
  | cpu ok =>
    have props : finish src ≤ Fdt.word src 8 + s.props := by
      unfold Child.Step.name at hi
      unfold Child.Step.props
      omega
    simp only [Child.Kind.matchesFile,countable,cpuName,a.name,eq,a.size,a.cpu_eq hi,a.tailAdd hi,
      a.accepts hs img props,a.rejects hs img props]

omit hs in
theorem terminal_eq {j : Nat} (lo : finish src ≤ Fdt.word src 8 + j) :
    Runtime.Iterator.endCheck dt j = Runtime.Iterator.endCheck src j := by
  unfold Runtime.Iterator.endCheck
  rw [a.hdr 36 (by decide)]
  generalize (Fdt.word src 36 - j) / 4 = fuel
  induction fuel generalizing j with
  | zero => rfl
  | succ _ ih =>
    rw [Runtime.Iterator.terminal,Runtime.Iterator.terminal,a.hdr 36 (by decide),a.token lo,
      ih (j := j+4) (by omega)]

theorem items_eq (img : Image) (p n : Nat) (xs : List Child.Item) (first : Bool) (pos k : Nat)
    (ok : positions src xs pos = true) :
    items img dt p n xs first pos k = items img src p n xs first pos k := by
  induction xs generalizing first pos k with
  | nil =>
    rw [positions,decide_eq_true_eq] at ok
    rw [items,items,a.terminal_eq ok]
  | cons x xs ih =>
    rw [positions,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [items,items,a.kind hs img _ _ _ ok.1,ih _ _ _ ok.2]

omit hs in
theorem metadata_eq (img : Image) {q : Child.Schedule} (n : Nat)
    (ok : cpuLayout src q = true) : metadata img dt q n = metadata img src q n := by
  simp only [cpuLayout,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact a.items_eq ok.1 img _ _ _ _ _ _ ok.2

end Layout
end M0.Runtime.Reloc.Family
