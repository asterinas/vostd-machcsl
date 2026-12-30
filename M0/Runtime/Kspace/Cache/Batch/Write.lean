import M0.Runtime.Kspace.Cache.Batch.Spec

/-! The linked implementation builds four page addresses, stores
them, then writes the last three and publishes the count. -/
namespace M0.Runtime.Kspace.Cache.Batch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read core load branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {base a : PAddr} {hit : Bool}

private def high : Saves := [(10,8),(12,16),(13,24),(14,32)]
private def low : Saves := [(10,40),(12,48),(19,56)]
private def firstOps : List Instruction :=
  (rv_ops% fill) ++ (storeOpsFor 18 4 firstPC high ++ [])
private def lastOps : List Instruction :=
  (rv_ops% more) ++ (storeOpsFor 18 4 secondPC low ++ (rv_ops% size))

private def upper (r : RegMap) (a : PAddr) :=
  let q := (((r.set 10 28672).set 12 24576).set 10 (value a 0)).set 12 (value a 1)
  (((q.set 13 20480).set 13 (value a 2)).set 14 16384).set 14 (value a 3)

private def lower (q : RegMap) (a : PAddr) :=
  let r := (((q.set 10 12288).set 10 (value a 4)).set 12 8192).set 12 (value a 5)
  (r.set 19 (value a 6)).set 10 7

def filled (r : RegMap) (a : PAddr) := lower (upper r a) a

private theorem highRun (r : RegMap) (m : Memory) (h : CanStore m (head base a)) :
    let p := (r.set 18 base).set 11 a
    Early.run fillPC ⟨p,m⟩ (fill ++ first) imageBank =
      some (morePC,⟨upper p a,install m (head base a)⟩) := by
  intro p
  have words : CanStore m (assignmentsAt 18 (upper p a) high) := h
  apply Instruction.link (ops := firstOps) (by kernel_rfl)
  simp only [firstOps,List.cons_append,List.nil_append]
  erw [core 10 28672,core 12 24576,Segment.add (value a 0),Segment.add (value a 1),
    core 13 20480,Segment.add (value a 2),core 14 16384,Segment.add (value a 3),
    writeAt 18 4 (r := upper p a) (xs := high) words]
  rfl

private theorem lowRun (r : RegMap) (m : Memory)
    (h : CanStore m (tail base a ++ [(count base,7)])) :
    let p := ((r.set 19 4096).set 18 base).set 11 a
    Early.run morePC ⟨upper p a,m⟩ (more ++ second ++ size) imageBank =
      some (hitPC,⟨filled p a,install m (tail base a ++ [(count base,7)])⟩) := by
  intro p
  obtain ⟨words,rest⟩ := CanStore.split (us := tail base a) (vs := [(count base,7)]) h
  obtain ⟨ok,slot⟩ := rest _ List.mem_cons_self
  let q := upper p a
  let lo := ((((q.set 10 12288).set 10 (value a 4)).set 12 8192).set 12 (value a 5)).set 19 (value a 6)
  have ready : CanStore m (assignmentsAt 18 lo low) := words
  apply Instruction.link (ops := lastOps) (by kernel_rfl)
  simp only [lastOps,List.cons_append,List.nil_append]
  erw [core 10 12288,Segment.add (value a 4),core 12 8192,Segment.add (value a 5),
    Segment.add (value a 6),writeAt 18 4 (r := lo) (xs := low) ready]
  erw [show secondPC + BitVec.ofNat 64 (low.length * 4) = sizePC by kernel_rfl]
  erw [core 10 7,Segment.store (op := .sd) ok slot 7,Steps.jump hitPC]
  rfl

theorem fillRun (h : Ready s base a true) (slots : CanStore s.mem (cells base a)) :
    Early.run fillPC s write imageBank =
      some (hitPC,⟨filled s.regs a,install s.mem (cells base a)⟩) := by
  have all := slots
  rw [cells,List.append_assoc] at all
  obtain ⟨firstStores,lastStores⟩ := CanStore.split all
  have result := Early.run_chain (highRun (s.regs.set 19 4096) _ firstStores)
    (lowRun s.regs _ lastStores)
  rw [set_known _ _ _ h.page,set_known _ _ _ h.ptr,set_known _ _ _ h.payload] at result
  rw [write,List.append_assoc (fill ++ first),List.append_assoc (fill ++ first),
    cells,List.append_assoc,install_append]
  exact result

theorem filled_keep (r : RegMap) (a : PAddr) (k : BitVec 5) (hk : k ∉ [10,12,13,14,19]) :
    (filled r a).get k = r.get k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := hk
  simp only [filled,upper,lower,RegMap.get,RegMap.set,ite_eq_right a₁,ite_eq_right a₂,
    ite_eq_right a₃,ite_eq_right a₄,ite_eq_right a₅]

end M0.Runtime.Kspace.Cache.Batch
