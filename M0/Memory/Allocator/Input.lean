import M0.Memory.Allocator.Enter

/-! Rewrite only the published fields read by the early allocator.
The encoding entails these writes are identities on the original memory. -/
namespace M0.Allocator
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


open Regions Regions.Normalize

theorem read_slice (xs : Bytes) (start off len : Nat) :
    read (slice xs start) off len = read xs (start + off) len := by
  induction len with
  | zero => rfl
  | succ n ih => rw [Early.read, Early.read, ih]; simp only [slice, Nat.add_assoc]

def project (vs : Bytes) (off : Nat) : List Region → Bytes
  | [] => vs
  | r :: rs => project (r.put vs off) (off + 24) rs

theorem project_eq (vs : Bytes) (off : Nat) (rs : List Region)
    (h : ∀ (i : Nat) (hi : i < rs.length), rs[i].atOffset vs (off + i*24)) :
    project vs off rs = vs := by
  induction rs generalizing off with
  | nil => rfl
  | cons r rs ih =>
    have hr := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.zero_mul, Nat.add_zero] at hr
    rw [project, Region.put_eq _ _ _ hr]
    apply ih
    intro i hi
    have hx := h (i+1) (by simpa using hi)
    rw [List.getElem_cons_succ, show off + (i+1)*24 = off + 24 + i*24 by omega] at hx
    exact hx

def seedFor (rs : List Region) (vs : Bytes) :=
  write (project vs 0x38 rs) 0x3038 8 (BitVec.ofNat 64 rs.length)

theorem seedFor_eq (rs : List Region) (vs : Bytes) (h : encodes (slice vs 0x38) rs) :
    seedFor rs vs = vs := by
  have hn := h.1
  rw [read_slice] at hn
  unfold seedFor
  rw [project_eq, Dram.unchanged _ hn]
  intro i hi
  have hx := h.2 i hi
  simp only [Region.atOffset, read_slice, slice, Nat.add_assoc] at hx ⊢
  exact hx

def chosen := linkedRegions.main

theorem usable : chosen ∈ expected ∧ chosen.tag = 8 ∧
    chosen.start.toNat = kernelEnd.toNat ∧ chosen.stop = dtb.toNat ∧
    chosen.start.toNat % 4096 = 0 ∧ chosen.size.toNat = 31600 * 4096 := by
  obtain ⟨hs,hn,he⟩ := linked_valid.mainSize
  exact ⟨linkedRegions.main_mem, rfl, hs, he, hs.symm ▸ linked_valid.kernelPage, hn⟩

theorem largest (x : Region) (hx : x ∈ expected) (ht : x.tag = 8) :
    x.size.toNat ≤ chosen.size.toNat :=
  linked_valid.largest (by decide +kernel) (by decide +kernel) x hx ht

end M0.Allocator
