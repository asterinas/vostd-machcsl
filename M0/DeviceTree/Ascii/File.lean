import M0.Runtime.Stack.File
import M0.DeviceTree.Ascii.Run

/-! Obtain the byte and doubleword premises directly from a DTB slice.
The wide path uses the mask from the linked read-only segment. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

private theorem maskByte : ∀ i : Fin 8, nthByte (n := 8) mask i.val = 128 := by decide +kernel

private theorem clearByte (x : BitVec 8) (h : x.toNat < 128) : x &&& 128 = 0#8 := by
  have valid : ∀ i : Fin 128, (BitVec.ofNat 8 i.val) &&& 128 = 0#8 := by decide +kernel
  simpa using valid ⟨x.toNat,h⟩

theorem clearWord (s : Bytes) (i : Nat) (h : ∀ j < 8, (s (i+j)).toNat < 128) :
    read s i 8 &&& mask = 0#64 := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  have mh := maskByte ⟨j,hj⟩
  change nthByte (n := 8) mask j = 128 at mh
  rw [nthByte,BitVec.extractLsb'_and,nthByte,BitVec.extractLsb'_zero]
  change nthByte (read s i 8) j &&& nthByte (n := 8) mask j = 0#8
  rw [nth_read _ _ _ _ hj,mh,clearByte _ (h j hj)]

variable [w : Stack.Window] {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem longFile (above : localBank.limit ≤ pa.toNat) (mapped : pa.toNat + dt.size ≤ 2^39)
    (st : Bytes) (m : Memory) (j : Nat) (hj : j+8 ≤ dt.size)
    (al : (Rust.linearVA pa + idx j).toNat % 8 = 0) :
    LongAt i.config.ram st (blob pa dt :: m) (Rust.linearVA pa + idx j) (read (Dtb.byte dt) j 8) := by
  let va := Rust.linearVA pa + idx j
  have hv : va.toNat = 0xffff800000000000 + pa.toNat + j := by
    simp [va,Rust.linearVA,idx]
    omega
  have hp : (physical va).toNat = pa.toNat+j := by
    rw [physical,ite_eq_right (by omega),physLinear]
    simp [hv]
    omega
  have hr : i.config.ram.contains i.config.dtb dt.size := i.supported.valid.reserved.2.2
  rw [i.address] at hr
  have valid : i.config.ram.contains (physical va) 8 := by
    unfold RamBank.contains at *
    omega
  change va.toNat % 8 = 0 at al
  have good : legal va 8 i.config.ram = true := by
    simp only [legal,Early.mapped,ite_eq_right (show ¬ 0xffffffff80200000 ≤ va.toNat by omega),
      Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨⟨by omega, by omega⟩,al⟩,by omega⟩,valid⟩
  have low : Stack.base.toNat + Stack.size ≤ localBank.limit := (@Stack.bounds w).2.2.2.2.2.1
  have off : ¬ (Span.mk Stack.base Stack.size st).covers (physical va) 8 = true := by
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have on : (blob pa dt).covers (physical va) 8 = true := by
    change (decide (pa.toNat ≤ (physical va).toNat) &&
      decide ((physical va).toNat + 8 ≤ pa.toNat + dt.size)) = true
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  have index : (blob pa dt).offset (physical va) = j := by simp [Span.offset,blob,hp]
  refine ⟨good,?_⟩
  change access (physical va) 8 none _ = _
  rw [access,ite_eq_right off,access,ite_eq_left on,Option.map_some,Span.read,index]
  rfl

theorem textFile (above : localBank.limit ≤ pa.toNat) (mapped : pa.toNat + dt.size ≤ 2^39)
    (m : Memory) (start n : Nat) (bound : start+n ≤ dt.size)
    (ascii : ∀ j < n, (Dtb.byte dt (start+j)).toNat < 128)
    (ro : 16 ≤ n → ∀ st, LongAt i.config.ram st (blob pa dt :: m) maskVA mask) :
    Text i.config.ram (blob pa dt :: m) (Rust.linearVA pa + idx start) n := by
  have pos (j : Nat) : atByte (Rust.linearVA pa + idx start) j = Rust.linearVA pa + idx (start+j) := by
    simp [atByte,idx,BitVec.ofNat_add,BitVec.add_assoc]
  refine ⟨by omega,?_,?_⟩
  · intro st j hj
    rw [pos]
    exact ⟨_,byteFile i above mapped st m (start+j) (by omega),ascii j hj⟩
  intro st j hj al
  rw [pos] at al ⊢
  have eq : Rust.linearVA pa + idx (start+j) + 8 = Rust.linearVA pa + idx (start+j+8) := by
    simp [idx,BitVec.ofNat_add,BitVec.add_assoc]
  have aligned : (Rust.linearVA pa + idx (start+j+8)).toNat % 8 = 0 := by
    rw [← eq,BitVec.toNat_add]
    change ((Rust.linearVA pa + idx (start+j)).toNat + 8) % 2^64 % 8 = 0
    omega
  rw [eq]
  refine ⟨_,_,longFile i above mapped st m (start+j) (by omega) al,
    longFile i above mapped st m (start+j+8) (by omega) aligned,ro (by omega) st,?_⟩
  have clear (k : Nat) (hk : k+8 ≤ n) : read (Dtb.byte dt) (start+k) 8 &&& mask = 0#64 := by
    apply clearWord
    intro l hl
    rw [Nat.add_assoc]
    exact ascii _ (by omega)
  rw [BitVec.and_or_distrib_right,Nat.add_assoc start j 8,clear _ (by omega),clear j (by omega)]
  rfl

theorem maskRead {bank : RamBank} (inside : localBank.Within bank)
    (above : localBank.limit ≤ pa.toNat) (st ro : Bytes) (m : Memory)
    (value : read ro maskOffset 8 = mask) :
    LongAt bank st (blob pa dt :: ⟨initRoPA,initRoSize,ro⟩ :: m) maskVA mask := by
  have off : ¬ (blob pa dt).covers (physical maskVA) 8 = true := by
    have low : (physical maskVA).toNat < localBank.limit := by
      rw [(@Stack.bounds w).2.2.2.2.2.2]
      decide +kernel
    intro over
    apply Nat.not_le_of_lt (Nat.lt_of_lt_of_le low above)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp over).1
  let c : Context := ⟨bank,blob pa dt,m,inside,above⟩
  have stackEnd := @Stack.ceiling w
  have bound : KA.stackTop.toNat ≤ (physical maskVA).toNat := by decide +kernel
  have upper : (physical maskVA).toNat + 8 ≤ localBank.limit := by
    rw [(@Stack.bounds w).2.2.2.2.2.2]
    decide +kernel
  have legal : legal maskVA 8 localBank = true := by
    have constant : mapped maskVA = true ∧ maskVA.toNat % 8 = 0 ∧
        (physical maskVA).toNat % 8 = 0 := by decide +kernel
    simp only [Early.legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨constant.1,constant.2.1⟩,constant.2.2⟩,
      Nat.le_trans (Nat.le_trans (Nat.le_add_right Stack.base.toNat _) stackEnd) bound,upper⟩
  refine ⟨c.legal legal,?_⟩
  have lo : ¬ (Span.mk Stack.base Stack.size st).covers (physical maskVA) 8 = true := by
    intro cv
    have has : (physical maskVA).toNat + 8 ≤ Stack.base.toNat + Stack.size :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp cv).2
    exact Nat.not_lt_of_ge (Nat.le_trans stackEnd bound)
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) has)
  have on' : (Span.mk initRoPA initRoSize ro).covers (physical maskVA) 8 = true := by
    change (Span.mk initRoPA initRoSize (fun _ => 0)).covers (physical maskVA) 8 = true
    decide +kernel
  rw [access,ite_eq_right lo,access,ite_eq_right off,access,ite_eq_left on']
  have off' : (Span.mk initRoPA initRoSize ro).offset (physical maskVA) = maskOffset := by
    change (physical maskVA).toNat - initRoPA.toNat = maskOffset
    decide +kernel
  simp only [Option.map_some,Span.set,Span.read,off',value]

end M0.Runtime.Ascii
