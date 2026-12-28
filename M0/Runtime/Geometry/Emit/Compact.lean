import M0.Runtime.Geometry.Emit.Link

/-! Branches at the entry of the in-place compaction pass. Empty and
singleton tables bypass its loop. The singleton path rewrites the count
but preserves the row and its padding. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def one : List Site :=
  rv_sites% KA.snapshot [KA.normalizeRegions + 0x316, KA.normalizeRegions + 0x31a]

def short (singleton : Bool) :=
  b27 ++ b28 ++ if singleton then b29 ++ one ++ b36 else b36.drop 1

def invalid := base + 0x41c

theorem oversize {s : Early.State} (h : 513 ≤ (s.regs.get 11).toNat) (bank : RamBank) :
    ∃ t, Early.run exit s b27 bank = some (invalid,t) ∧ t.mem = s.mem := by
  have eq : obligationsIn bank (fun _ => true) invalid (fun t => t.mem = s.mem) exit s b27 =
      (bcond .BGEU (s.regs.get 11) 513 = true ∧ s.mem = s.mem) := by kernel_rfl
  have cmp : bcond .BGEU (s.regs.get 11) 513 = true := by
    rw [bcond,Bool.not_eq_true']
    change decide ((s.regs.get 11).toNat < 513) = false
    exact decide_eq_false (Nat.not_lt_of_le h)
  exact soundIn (Eq.mpr eq ⟨cmp,rfl⟩)

private def stored (xs dst : Bytes) (single : Bool) : Memory :=
  if single then
    let a := Span.mk (phys tmp) 0x3008 xs
    [a.set (physical (tmp + 0x3000)) 8 (some 1),⟨phys destination,0x3000,dst⟩]
  else work xs dst

private theorem bypass (r : RegMap) (xs dst : Bytes) (x h : Addr) (single : Bool) :
    let out := stored xs dst single
    obligations (fun _ => false) Copy.entry (fun t => Merge.check t.regs = true ∧ t.mem = out)
      exit ⟨regs r (word single.toNat) x h,work xs dst⟩ (short single) =
        (true = true ∧ out = out) := by
  dsimp only
  cases single <;> kernel_rfl

theorem finishShort (single : Bool) {s : Early.State} {xs dst : Bytes} {x h : Addr}
    (hs : stage (work xs dst) (word single.toNat) x h s)
    (len : read xs 0x3000 8 = word single.toNat) :
    ∃ t, Early.run exit s (short single) = some (Copy.entry,t) ∧
      Merge.check t.regs = true ∧ t.mem = work xs dst := by
  obtain ⟨r,m⟩ := s
  unfold stage at hs
  split at hs
  case isFalse => contradiction
  rename_i ok
  obtain ⟨n,hx,hh,hm⟩ := hs
  dsimp only at ok n hx hh hm
  have eq := bypass r xs dst x h single
  dsimp only at eq
  have keep : stored xs dst single = work xs dst := by
    cases single
    · rfl
    have off : (Span.mk (phys tmp) 0x3008 xs).offset (physical (tmp + 0x3000)) = 0x3000 := by
      change (Span.mk (phys tmp) 0x3008 (fun _ => 0)).offset (physical (tmp + 0x3000)) = 0x3000
      decide +kernel
    change read xs 0x3000 8 = 1 at len
    simp only [stored,ite_true,Span.set,off,Dram.unchanged xs len]
    rfl
  rw [regs_eq ok n hx hh,keep] at eq
  rw [hm]
  exact Conditions.sound (Eq.mpr eq ⟨rfl,rfl⟩)

end M0.Runtime.Geometry.Normalize.Compact
