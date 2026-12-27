import M0.Runtime.Reloc.File
import M0.Runtime.Allocation.LookupSearch
import M0.DeviceTree.Node.Shape

/-! Byte equality at memcmp for a DTB key and a linked read-only string.
The kernel checks both addresses for every byte. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors
open M0.Runtime.Node.Property

def keyByte (img : Image) (a : PAddr) (x : BitVec 8) : Bool :=
  legal a 1 Stack.localBank && !inStack a 1 && inRO a 1 && roBytes img (roOffset a) == x

def equalKey (img : Image) (dt : File) (start : Nat) (q : PAddr) (n : Nat) :=
  (List.range n).all fun k => keyByte img (q + Ascii.idx k) (Dtb.byte dt (start+k))

structure Files {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (img : Image) (m : Memory) : Prop where
  inside : Stack.localBank.Within i.config.ram
  above : Stack.localBank.limit < pa.toNat
  mapped : pa.toNat + dt.size ≤ 2^39
  published : Node.PublishedFrom pa dt m img
  reader : Reader i.config.ram (Node.blob pa dt :: m) pa dt

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {a q : PAddr}

theorem Files.byte (f : Files i img m) {x : BitVec 8} (hit : keyByte img a x = true) (st : Bytes) :
    Byte i.config (Node.Cpus.memory st (Node.blob pa dt :: m)) a x := by
  simp only [keyByte,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hit
  obtain ⟨⟨⟨valid,skip⟩,isRO⟩,rfl⟩ := hit
  obtain ⟨rest,eq⟩ := f.published
  have good : legal a 1 i.config.ram = true := by
    simp only [Early.legal,Bool.and_eq_true,decide_eq_true_eq] at valid ⊢
    exact ⟨valid.1,f.inside.contains valid.2⟩
  have limit := (@Stack.bounds Stack.Window.initial).2.2.2.2.2.2
  have lt : (physical a).toNat + 1 ≤ initRoPA.toNat + initRoSize :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp isRO).2
  have miss : ¬ (Node.blob pa dt).covers (physical a) 1 = true := by
    intro on
    have above := f.above
    have he : pa.toNat ≤ (physical a).toNat := of_decide_eq_true (Bool.and_eq_true_iff.mp on).1
    omega
  change (Span.mk initStackPA initStackSize st).covers (physical a) 1 = false at skip
  change (Span.mk initRoPA initRoSize (roBytes img)).covers (physical a) 1 = true at isRO
  refine ⟨good,?_⟩
  rw [eq,Report.Word,Node.Cpus.memory,access,skip,ite_eq_right (by decide),access,ite_eq_right miss,
      access,ite_eq_left isRO]
  have single (r : Bytes) (j : Nat) : Early.read r j 1 = r j := by simp [Early.read]
  simp only [Option.map_some,Span.set,Span.read,single]
  rfl

theorem equalBytes {b : BootConfig} {m : Memory} {len : Nat}
    (pairs : ∀ k < len, ∃ x, Byte b m (a + Ascii.idx k) x ∧ Byte b m (q + Ascii.idx k) x) :
    Lookup.Equal b m a q len := by
  induction len generalizing a q with
  | zero => trivial
  | succ n ih =>
    have head := pairs 0 (by omega)
    simp [Ascii.idx] at head
    refine ⟨head,ih ?_⟩
    intro k hk
    have shift (v : PAddr) : v + 1 + Ascii.idx k = v + Ascii.idx (k+1) := by
      rw [Nat.add_comm k 1,Ascii.idx,Ascii.idx,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    rw [shift,shift]
    exact pairs (k+1) (by omega)

theorem Files.equal (f : Files i img m) {pos n : Nat} (bound : pos+n ≤ dt.size)
    (hit : equalKey img dt pos q n = true) (st : Bytes) :
    Lookup.Equal i.config (Node.Cpus.memory st (Node.blob pa dt :: m)) (location pa pos) q n := by
  apply equalBytes
  intro k hk
  have h := f.reader.file st (pos+k) (by omega)
  have eq : location pa pos + Ascii.idx k = Node.Name.location pa (pos+k) := by
    rw [location,Ascii.idx,Node.Name.location,BitVec.ofNat_add,BitVec.add_assoc]
  rw [eq]
  exact ⟨_,⟨h.1,h.2⟩,f.byte (List.all_eq_true.mp hit _ (List.mem_range.mpr hk)) st⟩

theorem Files.field (f : Files i img m) {pos : Nat} {key : Fdt.Name}
    (item : Item dt pos key) (valid : accepts img key = true) :
    Lookup.Field i.config (Node.blob pa dt :: m) pa dt pos key := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    beq_iff_eq] at valid
  have name : SupportedName img key :=
    ⟨valid.1,fun long => valid.2.resolve_left (Nat.not_lt.mpr long)⟩
  refine ⟨item,supportedText i f.inside (Nat.le_of_lt f.above) f.mapped f.reader.endOk
    f.published item name,?_⟩
  have ae := item.inside
  have he := f.reader.endOk
  have bound := located (j := Fdt.word dt 12 + keyOff dt pos) f.mapped (by omega)
  intro eq
  have z : (location pa (Fdt.word dt 12 + keyOff dt pos)).toNat = 0 :=
    congrArg BitVec.toNat eq
  omega

end M0.Runtime.Reloc
