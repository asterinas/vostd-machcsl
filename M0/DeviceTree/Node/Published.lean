import M0.DeviceTree.Node.CpuSource

/-! Recover the complete six-field FDT descriptor from the record
published by the boot path. The structure-block fields are read from
the same physical record as the string-table fields in Name.record. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.Report M0.Runtime.Allocation

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
  {m : Memory} {img : Image}

omit platform in
private theorem headerField (h : Published pa dt m) (st : Bytes)
    (above : globalPA.toNat + 56 ≤ pa.toNat) (off : Nat)
    (hit : (Span.mk globalPA 56 (fun _ => 0)).covers
      (globalPA + BitVec.ofNat 64 off) 4 = true := by decide +kernel)
    (pos : (Span.mk globalPA 56 (fun _ => 0)).offset (globalPA + BitVec.ofNat 64 off) = off :=
      by decide +kernel)
    (stack : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (globalPA + BitVec.ofNat 64 off) 4 ≠ true := by decide +kernel)
    (ro : (Span.mk initRoPA initRoSize (fun _ => 0)).covers
      (globalPA + BitVec.ofNat 64 off) 4 ≠ true := by decide +kernel) :
    Word (Cpus.memory st (blob pa dt :: m)) (globalPA + BitVec.ofNat 64 off) 4
      (Early.read (Find.raw pa dt) off 4) := by
  obtain ⟨bytes,rest,rfl⟩ := h
  have skip : (blob pa dt).covers (globalPA + BitVec.ofNat 64 off) 4 ≠ true := by
    intro overlap
    have lo : pa.toNat ≤ (globalPA + BitVec.ofNat 64 off).toNat :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp overlap).1
    have hi : (globalPA + BitVec.ofNat 64 off).toNat + 4 ≤ globalPA.toNat + 56 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
    omega
  rw [Cpus.memory,cons_word (s := ⟨initStackPA,initStackSize,st⟩) stack,cons_word skip,
    cons_word (s := ⟨initRoPA,initRoSize,bytes⟩) ro,
    head_word (s := ⟨globalPA,56,Find.raw pa dt⟩) hit]
  change (Span.mk globalPA 56 (Find.raw pa dt)).offset (globalPA + BitVec.ofNat 64 off) = off at pos
  rw [Span.read,pos]

theorem Published.globals (h : Published pa dt m)
    (i : Input machine dt pa fw) (ok : i.tailOK img = true) (st : Bytes) :
    Descriptor (Cpus.memory st (blob pa dt :: m)) pa dt := by
  have record := Name.record i ok h st
  have above : globalPA.toNat + 56 ≤ pa.toNat := by
    simp only [Input.tailOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Nat.le_trans (by decide +kernel : globalPA.toNat + 56 ≤ Input.Tail.apPA.toNat)
      (Nat.le_trans (Nat.le_add_right _ _) ok.2)
  have start := headerField h st above 24
  have len := headerField h st above 52
  rw [Find.loadStart] at start
  rw [Find.loadLength] at len
  refine ⟨record.base.2,record.size.2,?_,record.start.2,record.bytes.2,?_⟩
  · rw [← show (Rust.Fdt.word (Dtb.byte dt) 2).toNat = Fdt.word dt 8 from headerWord _ 2]
    simpa using start
  · rw [← show (Rust.Fdt.word (Dtb.byte dt) 9).toNat = Fdt.word dt 36 from headerWord _ 9]
    simpa using len

/-- Neither the first token nor the DTB's linear mapping is needed
to recover these words. Placement above the global data suffices. -/
theorem PublishedFrom.globals (h : PublishedFrom pa dt m img)
    (i : Input machine dt pa fw) (ok : i.tailOK img = true) (st : Bytes) :
    Descriptor (Cpus.memory st (blob pa dt :: m)) pa dt :=
  Published.globals h.descriptor i ok st

end M0.Runtime.Node
