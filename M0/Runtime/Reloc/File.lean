import M0.Runtime.Reloc.Access
import M0.DeviceTree.Ascii.File

/-! Discharge the symbolic memory interface from the real DTB slice,
the read-only image span and the existing placement bounds. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  (i : Input machine dt pa fw)

def location (pa : PAddr) (j : Nat) := Rust.linearVA pa + BitVec.ofNat 64 j

include i in
theorem page : pa.toNat % 8 = 0 := by
  have h : i.config.Valid := i.supported.valid
  have ha := h.aligned
  have hb := h.basePage
  have hc := h.sizePage
  have he := h.reserved.2.1
  rw [i.address,RamBank.limit] at he
  omega

theorem located {j : Nat} (mapped : pa.toNat + dt.size ≤ 2^39) (hj : j ≤ dt.size) :
    (location pa j).toNat = 0xffff800000000000 + pa.toNat + j := by
  simp [location,Rust.linearVA]
  omega

include i in
theorem environment {j : Nat} (mapped : pa.toNat + dt.size ≤ 2^39) (hj : j ≤ dt.size)
    (aligned : j % 8 = 0) (r : RegMap) :
    ∃ e : Env, e.base = location pa j ∧ e.regs = r := by
  have ht := page i
  have hv := located mapped hj
  exact ⟨⟨location pa j,r,by omega,by omega,by omega⟩,rfl,rfl⟩

def Slice (dt : File) (start n : Nat) (text : Bytes) : Prop :=
  start+n ≤ dt.size ∧ ∀ j < n, Dtb.byte dt (start+j) = text j

theorem Slice.read {start size : Nat} {text : Bytes} (h : Slice dt start size text)
    (j n : Nat) (bound : j+n ≤ size) :
    Early.read (Dtb.byte dt) (start+j) n = Early.read text j n := by
  apply bv_eq_of_bytes
  intro k hk
  rw [nth_read _ _ _ _ hk,nth_read _ _ _ _ hk,Nat.add_assoc,h.2 _ (by omega)]

variable [w : Stack.Window]

theorem Access.file {e : Env} {d : Data} {start : Nat}
    (base : e.base = location pa start) (slice : Slice dt start d.size d.text)
    (inside : Stack.localBank.Within i.config.ram) (above : Stack.localBank.limit < pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (m : Memory)
    (extra : Extra e d i.config.ram (Node.blob pa dt :: ⟨initRoPA,initRoSize,d.ro⟩ :: m)) :
    Access e d i.config.ram (Node.blob pa dt :: ⟨initRoPA,initRoSize,d.ro⟩ :: m) := by
  refine ⟨extra,inside,?_,?_⟩
  · intro st k n readOK
    simp only [readable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at readOK
    obtain ⟨⟨len,align⟩,lim⟩ := readOK
    have top := slice.1
    have pos : e.base + k = Rust.linearVA pa + BitVec.ofNat 64 (start+k.toNat) := by
      rw [base,location,BitVec.ofNat_add,← BitVec.add_assoc]
      simp
    rw [← slice.read _ _ lim]
    rcases len with rfl | rfl
    · rw [pos]
      have h := Stack.byteFile i (Nat.le_of_lt above) mapped st (⟨initRoPA,initRoSize,d.ro⟩ :: m)
        (start+k.toNat) (by omega)
      rw [show Early.read (Dtb.byte dt) (start+k.toNat) 1 = Dtb.byte dt (start+k.toNat) by
        simp [Early.read]]
      exact h
    have al : (e.base + k).toNat % 8 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,
        e.aligned,align]
    rw [pos] at al ⊢
    exact Ascii.longFile i (Nat.le_of_lt above) mapped st _ _ (by omega) al
  intro st a n skip hit
  have limit := (@Stack.bounds w).2.2.2.2.2.2
  have lt : (physical a).toNat + n ≤ initRoPA.toNat + initRoSize :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
  have miss : ¬ (Node.blob pa dt).covers (physical a) n = true := by
    intro on
    have he : pa.toNat ≤ (physical a).toNat := of_decide_eq_true (Bool.and_eq_true_iff.mp on).1
    omega
  change ¬ (Span.mk Stack.base Stack.size st).covers (physical a) n = true at skip
  change (Span.mk initRoPA initRoSize d.ro).covers (physical a) n = true at hit
  rw [bytes,access,ite_eq_right skip,access,ite_eq_right miss,access,ite_eq_left hit]
  rfl

end M0.Runtime.Reloc
