import M0.Boot.Paging.BssSteps
import M0.Boot.Paging.MappedLoop

/-! A decreasing byte count proves the complete BSS clearing loop. The
suffix passed to the induction hypothesis is disjoint from the byte just
written. Its contents may be arbitrary. -/

namespace M0.Bss
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable [platform : Board] [BootWindow]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

include hc

namespace Placement

variable {l : KernelLayout} (hloc : Placement l)
include hloc

theorem one (va : Addr) (old : BitVec 8) (hl : l.bssStart.toNat ≤ va.toNat)
    (hu : va.toNat < l.bssEnd.toNat) :
    path (GF := GF) cpu c l.bssLoop
      iprop(gprFile cpu (cursor l r va) ∗ bytesPointsTo (phys va) 1 (DFrac.own 1) old)
      (loopAt l.bssLoop) l.bssLoop
      iprop(gprFile cpu (cursor l r (va + 1)) ∗ bytesPointsTo (phys va) 1 (DFrac.own 1) 0) := by
  have ht := test cpu hc r hloc va
  rw [ite_eq_left hu] at ht
  unfold loopAt
  exact (ht.frame _).append ((store cpu hc r hloc va old hl hu).append ((advance cpu hc r hloc va).frame _))

theorem clear (bytes : Nat → BitVec 8) (n : Nat) (va : Addr)
    (hl : l.bssStart.toNat ≤ va.toNat) (hlen : va.toNat + n = l.bssEnd.toNat) :
    path (GF := GF) cpu c l.bssLoop
      iprop(gprFile cpu (cursor l r va) ∗ region (phys va) bytes n)
      (loopAt l.bssLoop) l.bssExit
      iprop(gprFile cpu (cursor l r l.bssEnd) ∗ region (phys va) (fun _ => 0) n) := by
  induction n generalizing va with
  | zero =>
    have he : va = l.bssEnd := BitVec.eq_of_toNat_eq (by simpa using hlen)
    subst va
    rw [region, region]
    have ht := test cpu hc r hloc l.bssEnd
    rw [ite_eq_right (Nat.lt_irrefl _)] at ht
    unfold loopAt
    exact (ht.skipSuffix _).frame _
  | succ n ih =>
    have hu : va.toNat < l.bssEnd.toNat := by omega
    have hn : (va + 1).toNat = va.toNat + 1 := by
      simp
      omega
    have hx := ih (va + 1) (by omega) (by omega)
    have hp : phys (va + 1) = phys va + 1 := by
      simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [BitVec.add_comm (1 : Addr)]
    rw [hp] at hx
    let front := bytesPointsTo (GF := GF) (phys va) 1 (DFrac.own 1) 0
    let tail := region (GF := GF) (phys va + 1) bytes n
    let cleared := region (GF := GF) (phys va + 1) (fun _ => 0) n
    have hstep := (one cpu hc r hloc va (bytes (phys va).toNat) hl hu).frame tail
    have htail := (hx.frame front).consequence
      (A := iprop((gprFile cpu (cursor l r (va + 1)) ∗ front) ∗ tail))
      (B := iprop(gprFile cpu (cursor l r l.bssEnd) ∗ front ∗ cleared))
      (by
        unfold tail
        iintro ⟨⟨Hr, Hf⟩, Ht⟩
        iframe Hr Hf Ht)
      (by
        unfold cleared
        iintro ⟨⟨Hr, Ht⟩, Hf⟩
        iframe Hr Hf Ht)
    rw [region, region]
    refine (hstep.reuse htail).consequence ?_ ?_
    · unfold tail
      iintro ⟨Hr, Hf, Ht⟩
      iframe Hr Hf Ht
    · unfold front cleared
      iintro H
      iexact H

/-- The code placement, BSS boundaries, old bytes and incoming registers
can all vary. Only ownership and the boot-leaf conditions are required. -/
theorem allBytes (bytes : Nat → BitVec 8) :
    path (GF := GF) cpu c l.bssLoop
      iprop(gprFile cpu (cursor l r l.bssStart) ∗ region (l.phys l.bssStart) bytes l.bssSize)
      (loopAt l.bssLoop) l.bssExit
      iprop(gprFile cpu (cursor l r l.bssEnd) ∗ region (l.phys l.bssStart) (fun _ => 0) l.bssSize) := by
  have h := clear cpu hc r hloc bytes l.bssSize l.bssStart (Nat.le_refl _) hloc.valid.bss_extent
  rw [KernelLayout.phys, hloc.valid.offset_eq]
  exact h

end Placement

theorem allBytes (bytes : Nat → BitVec 8) :
    path (GF := GF) cpu c loopPC
      iprop(gprFile cpu (atPtr r startVA) ∗ region startPA bytes size)
      loopRows exitPC
      iprop(gprFile cpu (atPtr r endVA) ∗ region startPA (fun _ => 0) size) := by
  exact Placement.allBytes cpu hc (M0.finalRegs r) here bytes

end M0.Bss
