import M0.Code.Move
import M0.Layout.Reference
import M0.Runtime.Early.EarlySequence
import M0.Memory.Copy.Step

/-! The compiler initializes the first seventeen bytes of each 24-byte
record. The remaining bytes are padding and retain their old contents. -/
namespace M0.Regions.Fill
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def put (xs : Bytes) := write (write (write xs 0 8 0) 8 8 0) 16 1 0

def storesAt (base : Addr) : Switch.Code :=
  rv_move% KA.snapshot (KA.parse_memory_regions [0] => base) [27, 30]

def advanceAt (base : Addr) : Switch.Code :=
  rv_move% KA.snapshot (KA.parse_memory_regions [0] => base) [30, 32]

def rowsAt (base : Addr) := storesAt base ++ advanceAt base

variable {base : Addr} (h : CodeRange base 0x54)

def stores (h : CodeRange base 0x54) : List Site :=
  [site (base + 0x40) (.store .sd 10 0 0)
     (rv_row% KA.snapshot [(rv_pc% KA.parse_memory_regions [27])]) rfl (h.atOffset 0x40 rfl (by decide)),
   site (base + 0x44) (.store .sd 10 0 8)
     (rv_row% KA.snapshot [(rv_pc% KA.parse_memory_regions [28])]) rfl (h.atOffset 0x44 rfl (by decide)),
   site (base + 0x48) (.store .sb 10 0 16)
     (rv_row% KA.snapshot [(rv_pc% KA.parse_memory_regions [29])]) rfl (h.atOffset 0x48 rfl (by decide))]

private theorem bounds {d : Addr} (hd : Copy.Range d 24) (k n : Nat)
    (hs : (k = 0 ∨ k = 8) ∧ n = 8 ∨ k = 16 ∧ n = 1) :
    let a := d + BitVec.ofNat 64 k
    let s := Span.mk (phys d) 24 (fun _ => 0)
    legal a n = true ∧ s.covers (physical a) n = true ∧ s.offset (physical a) = k := by
  obtain ⟨ha, hl, hu⟩ := hd
  have hk : k ≤ 16 := by omega
  have eq : (d + BitVec.ofNat 64 k).toNat = d.toNat + k := by simp; omega
  have high : 0xffffffff80200000 ≤ (d + BitVec.ofNat 64 k).toNat := by omega
  simp only [legal, mapped, physical, high, ite_true]
  simp only [Span.covers, Span.offset, phys,
    RamBank.contains, RamBank.limit,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_sub, eq]
  rcases hs with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega

def nextPC (base : Addr) (r : RegMap) (d : Addr) :=
  if d + 24 = r.get 11 then base + 0x52 else base + 0x40

variable (r : RegMap)
include h

theorem check (d : Addr) (xs : Bytes) (hd : Copy.Range d 24) :
    Early.run (base + 0x40) ⟨r.set 10 d, [⟨phys d, 24, xs⟩]⟩ (stores h) =
      some (base + 0x4c, ⟨r.set 10 d, [⟨phys d, 24, put xs⟩]⟩) := by
  have h0 := bounds hd 0 8 (by decide)
  have h8 := bounds hd 8 8 (by decide)
  have h16 := bounds hd 16 1 (by decide)
  unfold stores
  refine (run_store .sd 10 0 0 (d + 0) (base + 0x44) 0 (by rfl) (by rfl) ?_ (by rfl)
    h0.1 h0.2.1 h0.2.2).trans ?_
  · change base + 0x40 + 4 = base + 0x44
    rw [BitVec.add_assoc]
    rfl
  refine (run_store .sd 10 0 8 (d + 8) (base + 0x48) 8 (by rfl) (by rfl) ?_ (by rfl)
    h8.1 h8.2.1 h8.2.2).trans ?_
  · change base + 0x44 + 4 = base + 0x48
    rw [BitVec.add_assoc]
    rfl
  refine (run_store .sb 10 0 16 (d + 16) (base + 0x4c) 16 (by rfl) (by rfl) ?_ (by rfl)
    h16.1 h16.2.1 h16.2.2).trans ?_
  · change base + 0x48 + 4 = base + 0x4c
    rw [BitVec.add_assoc]
    rfl
  rfl

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

theorem storePath (d : Addr) (xs : Bytes) (hd : Copy.Range d 24) :
    path (GF := GF) cpu c (base + 0x40)
      iprop(gprFile cpu (r.set 10 d) ∗ block (phys d) 24 xs)
      (storesAt base) (base + 0x4c)
      iprop(gprFile cpu (r.set 10 d) ∗ block (phys d) 24 (put xs)) := by
  have hs := Early.run_path cpu c hc _ _ _ _ _ (check h r d xs hd)
  refine hs.consequence ?_ ?_
  · simp only [State.own, owns, Span.own]
    iintro ⟨Hr, H⟩
    iframe Hr H
  · simp only [State.own, owns, Span.own]
    iintro ⟨Hr, H, _⟩
    iframe Hr H

theorem advance (d : Addr) :
    path (GF := GF) cpu c (base + 0x4c) (gprFile cpu (r.set 10 d))
      (advanceAt base) (nextPC base r d) (gprFile cpu (r.set 10 (d + 24))) := by
  have h1 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (base + 0x4c)
    (base + 0x4e) 24#12 10 10 (by decide) (r.set 10 d)
  have hr : (r.set 10 d).set 10 ((r.set 10 d).get 10 + BitVec.signExtend 64 24#12) =
      r.set 10 (d + 24) := by
    rw [show (r.set 10 d).get 10 = d by rfl, show BitVec.signExtend 64 24#12 = 24 by decide]
    funext i
    by_cases hi : i = 10#5 <;> simp [RegMap.set, hi]
  rw [hr] at h1
  let q := r.set 10 (d + 24)
  have hj : base + 0x4e + BitVec.signExtend 64 0x1ff2#13 = base + 0x40 := by
    rw [BitVec.add_assoc]
    rfl
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (base + 0x4e)
    (base + 0x52) 0x1ff2#13 10 11 (by decide) .BNE q (by
      rw [hj]
      exact (h.atOffset 0x40 rfl (by decide)).2.1)
  have hp : (if bcond .BNE (q.get 10) (q.get 11) then
      base + 0x4e + BitVec.signExtend 64 0x1ff2#13 else base + 0x52) = nextPC base r d := by
    rw [show q.get 10 = d + 24 by rfl, show q.get 11 = r.get 11 by rfl, hj]
    simp [bcond, nextPC]
  rw [hp] at hb
  unfold advanceAt
  refine stepAt hc (h1.frameL _) ?_ (h.atOffset 0x4c rfl (by decide)) ?_
  · refine stepAt hc (hb.frameL _) (done cpu _ _ _) (h.atOffset 0x4e rfl (by decide)) ?_
    change base + 0x4e + 4 = base + 0x52
    rw [BitVec.add_assoc]
    rfl
  · change base + 0x4c + 2 = base + 0x4e
    rw [BitVec.add_assoc]
    rfl

end M0.Regions.Fill
