import M0.Runtime.Processors.MapScan
import M0.DeviceTree.Node.Short
import M0.DeviceTree.Node.ChildName
import M0.DeviceTree.Node.CpuSource

/-! Connect the short-name branch to bytes in the same DTB that
the specification parsed. In particular, cpu-map is a topology node,
and its own properties cannot turn it into a hart. -/

namespace M0.Runtime.Allocation.Processors.CpuMap
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report
open M0.Runtime.Node.Cpus

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

/-- The short branch that requires neither a unit-address split
nor a three-byte comparison with the CPU key. -/
def Skippable (name : Fdt.Name) : Prop :=
  0 < name.length ∧ name.length ≤ 15 ∧ name.length ≠ 3 ∧ 64 ∉ name ∧ 0 ∉ name

theorem topology : Skippable (Fdt.ascii "cpu-map") := by unfold Skippable; decide +kernel

private theorem unchanged (name : Fdt.Name) (plain : 64 ∉ name) :
    name.takeWhile (· != 64) = name := by
  induction name with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ 64 := by intro e; subst x; exact plain List.mem_cons_self
    rw [List.takeWhile_cons_of_pos (p := fun y : Nat => y != 64) (a := x) (bne_iff_ne.mpr ne),ih]
    exact fun h => plain (List.mem_cons_of_mem _ h)

theorem Skippable.hartId {node : Fdt.Node} (h : Skippable node.name) (dt : File) :
    Fdt.hartId dt node = none := by
  have off : node.named "cpu" = false := by
    rw [Fdt.Node.named,unchanged node.name h.2.2.2.1,beq_eq_false_iff_ne]
    exact fun eq => h.2.2.1 (congrArg List.length eq)
  exact Fdt.hartId_nonCpu dt off

theorem hartId (dt : File) (node : Fdt.Node) (h : node.name = Fdt.ascii "cpu-map") :
    Fdt.hartId dt node = none :=
  Skippable.hartId (by rw [h]; exact topology) dt

/-- Omitting the node leaves both count and order of the specification's
remaining hart IDs unchanged. -/
theorem omitMap (dt : File) (node : Fdt.Node) (h : node.name = Fdt.ascii "cpu-map")
    (before rest : List Fdt.Node) :
    (before ++ node :: rest).filterMap (Fdt.hartId dt) =
      (before ++ rest).filterMap (Fdt.hartId dt) := by
  simp [List.filterMap_append,hartId dt node h]

variable {b : BootConfig} {m : Memory} {dt : File} {pa : PAddr} {pos left : Nat}
  {name : Fdt.Name} {st : Bytes}

/-- The two return fields of the child iterator that the machine
actually inspects before skipping a topology node. -/
structure Returned (st : Bytes) (a : PAddr) (n : Nat) : Prop where
  ptr : read st 0x3e00 8 = a
  len : read st 0x3e08 8 = BitVec.ofNat 64 n

theorem Returned.node {a : PAddr} {n : Nat} (h : Returned st a n) (m : Memory) :
    Word (memory st m) childPA 8 a := by
  have hit : (Span.mk initStackPA initStackSize st).covers childPA 8 = true := by
    change (Span.mk initStackPA initStackSize (fun _ => 0)).covers childPA 8 = true
    decide +kernel
  rw [memory,head_word hit]
  simp only [Span.read,Span.offset,show childPA.toNat - initStackPA.toNat = 0x3e00 by decide +kernel]
  exact h.ptr

theorem Returned.length {a : PAddr} {n : Nat} (h : Returned st a n) (m : Memory) :
    Word (memory st m) Name.lengthPA 8 (BitVec.ofNat 64 n) := by
  have hit : (Span.mk initStackPA initStackSize st).covers Name.lengthPA 8 = true := by
    change (Span.mk initStackPA initStackSize (fun _ => 0)).covers Name.lengthPA 8 = true
    decide +kernel
  rw [memory,head_word hit]
  simp only [Span.read,Span.offset,show Name.lengthPA.toNat - initStackPA.toNat = 0x3e08 by decide +kernel]
  exact h.len

theorem Plain.nonzero {a : PAddr} {n : Nat} (p : Plain b m a n) (hn : 0 < n) : a ≠ 0 := by
  obtain ⟨_,byte,_⟩ := p 0 hn
  have good := byte.legal
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at good
  simp only [legal,Bool.and_eq_true] at good
  intro e
  subst a
  exact (by decide +kernel : Early.mapped 0 ≠ true) good.1.1.1

theorem plain (reader : Node.Property.Reader b.ram m pa dt)
    (h : Fdt.cstr dt pos left = some name) (short : Skippable name) (st : Bytes) :
    Plain b (memory st m) (Node.Name.location pa pos) name.length := by
  intro j hj
  have data := (Node.Name.keyBytes h).2 j hj
  have valid : pos+j < dt.size := by
    by_cases bad : pos+j < dt.size
    · exact bad
    exfalso
    rw [Binary.File.byte,ite_eq_right bad] at data
    exact short.2.2.2.2 data
  have raw := reader.file st (pos+j) valid
  rw [Node.Name.location,BitVec.ofNat_add,← BitVec.add_assoc] at raw
  refine ⟨Dtb.byte dt (pos+j),⟨raw.1,raw.2⟩,?_⟩
  have ne : dt.byte (pos+j) ≠ 64 := fun e => short.2.2.2.1 (e ▸ data)
  have small : dt.byte (pos+j) < 256 := by
    rw [Binary.File.byte,ite_eq_left valid]
    exact Nat.mod_lt _ (by decide)
  intro eq
  have e := congrArg BitVec.toNat eq
  change (BitVec.setWidth 64 (BitVec.ofNat 8 (dt.byte (pos+j)))).toNat = 64 at e
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat] at e
  omega

theorem returnedTag (reader : Node.Property.Reader b.ram m pa dt)
    (h : Fdt.cstr dt pos left = some name) (short : Skippable name)
    (ret : Returned st (Node.Name.location pa pos) name.length) :
    Tag b (memory st m) (Node.Name.location pa pos) name.length :=
  ⟨ret.length m,short.1,short.2.1,short.2.2.1,plain reader h short st⟩

end M0.Runtime.Allocation.Processors.CpuMap
