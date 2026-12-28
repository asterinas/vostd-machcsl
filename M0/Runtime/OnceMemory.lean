import M0.Runtime.Supervisor
import M0.Memory.Init.InitMemPostFdt

/-! The Once initializers only fetch code and use stack slots in the
linked image. Reserving the DTB at any legal address leaves these
resources available, regardless of the file length. -/

namespace M0.Runtime
open MachCSL M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

structure OnceCode [platform : Board] (img : Image) : Prop extends Parser img where
  once : codeOK img rows = true
  onceLayout : img.postFdtLayoutOK = true

theorem OnceCode.onBoard {source : Board} [platform : Board] [BootWindow] {img : Image}
    (h : @OnceCode source img) : OnceCode img := by
  obtain ⟨base, checked, layout⟩ := h
  refine ⟨Parser.onBoard base, checked, ?_⟩
  simp only [Image.postFdtLayoutOK, Bool.and_eq_true] at layout ⊢
  exact ⟨moveCode layout.1 (by decide +kernel), moveSlots layout.2 (by decide +kernel)⟩

namespace Input

/-- Transfer checks for a fixed code or stack allocation below a boundary
when the additional reservations start at or above that boundary. -/
def KeepsBelow (r s : FreeRAM) (limit : Nat) : Prop :=
  ∀ (p : PAddr) (n : Nat), p.toNat + n ≤ limit → r.allows p n = true → s.allows p n = true

namespace KeepsBelow
variable {r s : FreeRAM} {limit : Nat}

theorem reserve (h : KeepsBelow r s limit) (a : PAddr) (size : Nat) (ha : limit ≤ a.toNat) :
    KeepsBelow r (s.takeRange a size) limit := by
  intro p n hp free
  exact (Bool.and_eq_true _ _).mpr ⟨h p n hp free, decide_eq_true (Or.inr (Nat.le_trans hp ha))⟩

theorem rowsOK (h : KeepsBelow r s limit) (code : Switch.Code) (ok : r.rowsOK code = true)
    (below : (pcs code).all (fun p => decide (p.toNat + 4 ≤ limit)) = true := by decide +kernel) :
    s.rowsOK code = true := by
  simp only [FreeRAM.rowsOK, List.all_eq_true, decide_eq_true_eq] at ok below ⊢
  exact fun p hp => h p 4 (below p hp) (ok p hp)

theorem takeRows (h : KeepsBelow r s limit) (code : Switch.Code) :
    KeepsBelow (r.takeRows code) (s.takeRows code) limit := by
  intro p n hp free
  simp only [FreeRAM.takeRows, Bool.and_eq_true] at free ⊢
  exact ⟨h p n hp free.1, free.2⟩

theorem slotsOK (h : KeepsBelow r s limit) (xs : Slots) (ok : r.slotsOK xs = true)
    (below : xs.all (fun q => decide (q.1.toNat + q.2 ≤ limit)) = true := by decide +kernel) :
    s.slotsOK xs = true := by
  simp only [FreeRAM.slotsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok below ⊢
  exact ⟨fun q hq => h q.1 q.2 (below q hq) (ok.1 q hq), ok.2⟩

end KeepsBelow

abbrev parserRAM := afterConsole afterStub

def onceRAM (base : PAddr) (file : File) := afterBlob parserRAM base file.size

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw)

theorem keepImage {img : Image} (hc : Parser img) (fits : img.fits i.config = true) :
    KeepsBelow parserRAM.takeSbi.takeParser (onceRAM pa dt) (Bss.startPA.toNat + Bss.size) := by
  have start := i.afterBssEnd hc fits
  have top : i.config.ram.contains i.config.dtb dt.size := i.supported.valid.reserved.2.2
  rw [i.address] at top
  have bound : pa.toNat + dt.size < 2^64 := Nat.lt_of_le_of_lt top.2 i.supported.valid.top
  have len : 40 ≤ dt.size := i.supported.valid.header
  have same : KeepsBelow parserRAM.takeSbi.takeParser parserRAM.takeSbi.takeParser
      (Bss.startPA.toNat + Bss.size) := fun _ _ _ h => h
  exact (same.reserve pa 40 start).reserve (pa + 40) (dt.size - 40) (by simp; omega)

theorem onceFree {img : Image} (hc : Parser img) (fits : img.fits i.config = true) :
    (onceRAM pa dt).rowsOK rows = true ∧
    ((onceRAM pa dt).takeRows rows).slotsOK stackSlots = true := by
  have h := i.keepImage hc fits
  exact ⟨h.rowsOK rows (by decide +kernel), (h.takeRows rows).slotsOK stackSlots (by decide +kernel)⟩

end Input
end M0.Runtime
