import M0.DeviceTree.ISA.IsaBeginResult

/-! The linked ISA probe allocates 736 bytes. Its thirteen stores use
the same relative ordering as count_processors with different immediates.
The return address resides in the high saved-register span. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc.IsaBegin
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.Allocation M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

open M0.Runtime.Allocation.Processors (Pair stores advance)

def sp := Runtime.Stack.addr 0x3c70
def pushed (r : RegMap) := r.set 2 sp

def tail : List Pair := [(8,0x2d0),(9,0x2c8),(18,0x2c0),(19,0x2b8),(20,0x2b0),
  (21,0x2a8),(22,0x2a0),(23,0x298),(24,0x290),(25,0x288),(26,0x280),(27,0x278)]

def addr (c : Pair) := physical (sp + BitVec.signExtend 64 c.2)

def Fits (c : Pair) : Prop :=
  legal (sp + BitVec.signExtend 64 c.2) 8 imageBank = true ∧
  (initStackPA+0x3ee8).toNat ≤ (addr c).toNat ∧
  (addr c).toNat + 8 ≤ (initStackPA+0x3ee8).toNat + 96 ∧
  ((View.Interval.mk (addr c).toNat 8).inside ⟨(KA.stackTop-0x280).toNat,0x1a8⟩ ∨
   (View.Interval.mk (addr c).toNat 8).inside ⟨savePA.toNat,0x28⟩)

instance (c : Pair) : Decidable (Fits c) := by unfold Fits View.Interval.inside; infer_instance

private theorem fits : ∀ c ∈ tail, Fits c := by
  simp only [tail,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

variable {b : BootConfig} {r : RegMap} {m : Memory}

private theorem putShape (a : PAddr) (n : Nat) (v : BitVec (8*n)) (m : Memory) :
    (put a n v m).map View.area = m.map View.area := by
  induction m with
  | nil => rfl
  | cons h t ih =>
    rw [put]
    split
    · rfl
    simp only [List.map_cons,ih]

private theorem saveTail (p : Plan b allowHigh) (r : RegMap) (mem : Space b m)
    (cont : Allocation.Stack.Cont) (pc : PAddr) (cs : List Pair) (fit : ∀ c ∈ cs, Fits c) :
    ∃ t, stores b.ram cont pc cs (pc,⟨pushed r,m⟩) =
      cont (advance pc cs,⟨pushed r,t⟩) ∧ Writes m t (initStackPA+0x3ee8) 96 := by
  induction cs generalizing pc m with
  | nil => exact ⟨m,rfl,.refl _ _ _⟩
  | cons c cs ih =>
    obtain ⟨legal,lo,hi,inside⟩ := fit c List.mem_cons_self
    have slot : Has m (addr c) 8 := inside.elim (hasInside mem.low) (hasInside mem.high)
    have write := Writes.store m (addr c) 8 ((pushed r).get c.1)
    have more := mem.transport (t := put (addr c) 8 ((pushed r).get c.1) m) (putShape ..)
    obtain ⟨t,exec,w⟩ := ih more (pc+Processors.width c)
      (fun d hd => fit _ (List.mem_cons_of_mem _ hd))
    refine ⟨t,?_,(write.widen lo hi).trans w⟩
    simp only [stores,ite_true]
    rw [store (op := .sd) (r := pushed r) (rs := 2) (rt := c.1) (k := c.2)
      (va := sp+BitVec.signExtend 64 c.2) rfl rfl (p.legal _ 8 legal) slot,Option.bind_some]
    exact exec

theorem save (p : Plan b allowHigh) (mem : Space b m) (stack : r.get 2 = KernelInit.linked.second)
    (link : r.get 1 = (rv_pc% KA.ostdInit [6])) :
    ∃ t, program.step b.ram KA.extensionInit ⟨r,m⟩ =
      suffixRun extensionInit_at0 14 b.ram ((rv_pc% KA.extensionInit [14]),⟨pushed r,t⟩) ∧
      Writes m t (initStackPA+0x3ee8) 104 ∧
      Word t (initStackPA+0x3f48) 8 (rv_pc% KA.ostdInit [6]) := by
  let q := r.set 2 KernelInit.linked.second
  have eq : program.step b.ram KA.extensionInit ⟨q,m⟩ =
      (Act.run (rv_pc% KA.extensionInit [1]) (rv_pc% KA.extensionInit [2]) ⟨pushed q,m⟩
        (.store .sd 2 1 0x2d8) b.ram).bind
        (stores b.ram (suffixRun extensionInit_at0 14 b.ram) (rv_pc% KA.extensionInit [2]) tail) := by unfold q; kernel_rfl
  rw [show q = r from set_known _ _ _ stack] at eq
  have ra : Has m (initStackPA+0x3f48) 8 := hasInside mem.high (by unfold View.Interval.inside; decide +kernel)
  have storeRA := Writes.store m (initStackPA+0x3f48) 8 ((pushed r).get 1)
  have more := mem.transport (t := put (initStackPA+0x3f48) 8 ((pushed r).get 1) m) (putShape ..)
  obtain ⟨t,run,w⟩ := saveTail p r more (suffixRun extensionInit_at0 14 b.ram) (rv_pc% KA.extensionInit [2]) tail fits
  refine ⟨t,?_,?_,?_⟩
  · rw [eq,store (op := .sd) (r := pushed r) (rs := 2) (rt := 1) (k := 0x2d8)
      (va := sp+0x2d8) (a := initStackPA+0x3f48) rfl rfl (p.legal _ 8) ra,Option.bind_some]
    exact run
  · exact (storeRA.widen (by decide +kernel) (by decide +kernel)).trans
      (w.widen (by decide +kernel) (by decide +kernel))
  · rw [← link]
    exact w.keep (same ra ((pushed r).get 1)) (by decide +kernel)

end M0.Runtime.Reloc.IsaBegin
