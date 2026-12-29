import M0.Code.Advance
import M0.Runtime.Geometry.Emit.Proof

/-! Branches at the entry of the in-place compaction pass. Empty and
singleton tables bypass its loop. The singleton path rewrites the count
but preserves the row and its padding. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def one : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.normalizeRegions [265]), (rv_pc% KA.normalizeRegions [267])]

def short (singleton : Bool) :=
  normalizeRegions_at260 ++ normalizeRegions_at262 ++ if singleton then normalizeRegions_at263 ++ one ++ normalizeRegions_at299 else normalizeRegions_at299.drop 1

def invalid := rv_next% base [346]

theorem oversize {s : Early.State} (h : 513 ≤ (s.regs.get 11).toNat) (bank : RamBank) :
    ∃ t, Early.run exit s normalizeRegions_at260 bank = some (invalid,t) ∧ t.mem = s.mem := by
  have eq : obligationsIn bank (fun _ => true) invalid (fun t => t.mem = s.mem) exit s normalizeRegions_at260 =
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

structure Start (r : RegMap) (n : Nat) : Prop where
  stack : r.get 2 = sp
  output : r.get 8 = Collect.output
  length : r.get 11 = word n
  addr : r.get 12 = tmp + 0x3000
  capacity : r.get 19 = 0x3000

def startRegs (r : RegMap) (n : Nat) :=
  ((((r.set 2 sp).set 8 Collect.output).set 11 (word n)).set 12 (tmp+0x3000)).set 19 0x3000

theorem Start.eq {r : RegMap} {n : Nat} (h : Start r n) : startRegs r n = r := by
  rw [startRegs,set_known r _ _ h.stack,set_known r _ _ h.output,set_known r _ _ h.length,
    set_known r _ _ h.addr,set_known r _ _ h.capacity]

private theorem bypass (r : RegMap) (xs dst : Bytes) (single : Bool) :
    let out := stored xs dst single
    obligations (fun _ => false) Copy.entry (fun t => Merge.check t.regs = true ∧ t.mem = out)
      exit ⟨startRegs r single.toNat,work xs dst⟩ (short single) =
        (true = true ∧ out = out) := by
  dsimp only
  cases single <;> kernel_rfl

theorem finishShort (single : Bool) {r : RegMap} {xs dst : Bytes}
    (hs : Start r single.toNat) (len : read xs 0x3000 8 = word single.toNat) :
    ∃ t, Early.run exit ⟨r,work xs dst⟩ (short single) = some (Copy.entry,t) ∧
      Merge.check t.regs = true ∧ t.mem = work xs dst := by
  have eq := bypass r xs dst single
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
  rw [hs.eq,keep] at eq
  exact Conditions.sound (Eq.mpr eq ⟨rfl,rfl⟩)

end M0.Runtime.Geometry.Normalize.Compact
