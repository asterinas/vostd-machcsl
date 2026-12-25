import M0.EarlyMemory
import MachCSL.Binary.Function
import M0.Copy.Rows

/-! Contract for the aligned, whole-doubleword branch of the linked memcpy.
The caller owns disjoint buffers and receives both, plus the ABI return PC. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Early

/-- The whole range is aligned and stays within the high 2 MiB leaf. -/
structure Range (a : Addr) (n : Nat) : Prop where
  aligned : a.toNat % 8 = 0
  lower : 0xffffffff80200000 ≤ a.toNat
  upper : a.toNat + n ≤ 0xffffffff80400000

instance (a : Addr) (n : Nat) : Decidable (Range a n) :=
  decidable_of_iff (a.toNat % 8 = 0 ∧ 0xffffffff80200000 ≤ a.toNat ∧
      a.toNat + n ≤ 0xffffffff80400000)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.aligned, h.lower, h.upper⟩⟩

def returned (r : RegMap) (v : Addr) : RegMap :=
  let d := r.get 10 + r.get 12
  let s := r.get 11 + r.get 12
  (((((((r.set 6 entry).set 11 s).set 12 0).set 13 d).set 14 d).set 15 (r.get 12)).set 16 s).set 17 v

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def spec (cpu : CPU) (r : RegMap) (d s len : Addr) (xs ys : Bytes) : Binary.Contract GF where
  entry := entry
  pre := iprop(gprFile cpu r ∗ block (phys s) len.toNat xs ∗ block (phys d) len.toNat ys)
  code := rows
  exitPC := jumpPc (r.get 1)
  post := iprop(gprFile cpu (returned r (read xs (len.toNat - 8) 8)) ∗
    block (phys s) len.toNat xs ∗ block (phys d) len.toNat xs)

def Memcpy (cpu : CPU) (c : MConf) : Prop :=
  ∀ (r : RegMap) (d s len : Addr) (xs ys : Bytes),
    r.get 10 = d → r.get 11 = s → r.get 12 = len →
    Range d len.toNat → Range s len.toNat → 16 ≤ len.toNat → len.toNat % 8 = 0 →
    (spec (GF := GF) cpu r d s len xs ys).Valid phys (T cpu) cpu c

end M0.Copy
