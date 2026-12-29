import M0.Runtime.Allocation.CopyPage

/-! Register invariant at the head of the AP loop. The compiler counts
down in bytes while advancing the direct-map table pointer. A slot holds
the physical destination value returned by the allocator. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def loopPC := rv_pc% KA.copyBsp [59]
def exitPC := rv_pc% KA.copyBsp [76]
def pageLink := rv_pc% KA.copyBsp [63]
def offset : PAddr := 0xffff800000000000
def left (b : BootConfig) (j : Nat) := BitVec.ofNat 64 (8 * (b.harts - 1 - j))
def ptr (b : BootConfig) (j : Nat) := direct (slot b j)

structure LoopRegs (b : BootConfig) (j : Nat) (r : RegMap) : Prop where
  sp : r.get 2 = callerSP
  count : r.get 8 = BitVec.ofNat 64 (b.harts - 1)
  tablePtr : r.get 9 = direct (table b)
  size : r.get 18 = 4096
  source : r.get 19 = KA.cpuLocal
  todo : r.get 21 = left b j
  linear : r.get 22 = offset
  slotPtr : r.get 23 = ptr b j

variable {b : BootConfig} {j : Nat} {r t : RegMap}

theorem LoopRegs.keep (h : LoopRegs b j r) (sp : t.get 2 = callerSP) (k : Keeps r t) :
    LoopRegs b j t :=
  ⟨sp, (k 8 (by decide)).trans h.count, (k 9 (by decide)).trans h.tablePtr,
    (k 18 (by decide)).trans h.size, (k 19 (by decide)).trans h.source,
    (k 21 (by decide)).trans h.todo, (k 22 (by decide)).trans h.linear,
    (k 23 (by decide)).trans h.slotPtr⟩

structure StoreArgs (b : BootConfig) (j : Nat) (r : RegMap) (d : PAddr) : Prop
    extends LoopRegs b j r where
  allocated : r.get 20 = d
  advanced : r.get 24 = ptr b (j+1)

theorem StoreArgs.keep {d : PAddr} (h : StoreArgs b j r d) (sp : t.get 2 = callerSP) (k : Keeps r t) :
    StoreArgs b j t d :=
  ⟨h.toLoopRegs.keep sp k, (k 20 (by decide)).trans h.allocated, (k 24 (by decide)).trans h.advanced⟩

theorem ptr_succ (b : BootConfig) (j : Nat) : ptr b (j+1) = ptr b j + 8 := by
  change direct (wordAt (table b) (j+1)) = direct (wordAt (table b) j) + 8
  rw [wordAt_succ, direct_add]

theorem Plan.less {allowHigh : Bool} (p : Plan b allowHigh) (more : j < b.harts - 1) :
    left b j + 0xfffffffffffffff8 = left b (j+1) := by
  have := p.count
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  change ((8 * (b.harts-1-j)) % 2^64 + 18446744073709551608) % 2^64 =
    (8 * (b.harts-1-(j+1))) % 2^64
  omega

theorem Plan.more {allowHigh : Bool} (p : Plan b allowHigh) (j : Nat) :
    (left b j != 0) = decide (j < b.harts - 1) := by
  have := p.count
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
  have h : (left b j).toNat = 8 * (b.harts - 1 - j) := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro nz
    apply Classical.byContradiction
    intro hn
    apply nz
    apply BitVec.eq_of_toNat_eq
    change (left b j).toNat = 0
    omega
  · intro lt z
    rw [z] at h
    change 0 = _ at h
    omega

def issued (r : RegMap) :=
  (((r.set 10 4096).set 11 4096).set 1 (PcRel.upper (rv_pc% KA.copyBsp [61]) KA.earlyAlloc)).set 1 pageLink

theorem issue (h : LoopRegs b j r) (m : Memory) :
    program.step b.ram loopPC ⟨r,m⟩ = some (KA.earlyAlloc, ⟨issued r,m⟩) := by
  have eq : program.step b.ram loopPC ⟨r.set 18 4096,m⟩ =
      some (KA.earlyAlloc, ⟨issued (r.set 18 4096),m⟩) := by kernel_rfl
  rw [set_known _ _ _ h.size] at eq
  exact eq

theorem issueKeeps (r : RegMap) : Keeps r (issued r) :=
  (((Keeps.write r 10 _).trans (Keeps.write _ 11 _)).trans (Keeps.write _ 1 _)).trans
    (Keeps.write _ 1 _)

theorem Returns.keeps {a : PAddr} (h : Returns r t a) : Keeps r t := by
  intro i hi
  by_cases e : i = 3
  · subst i; exact h.gp
  have ne : i.toNat ≠ 3 := fun eq => e (BitVec.eq_of_toNat_eq eq)
  exact h.saved i (by omega)

theorem issuePage {m : Memory} (p : Plan b) (more : j < b.harts - 1)
    (h : LoopRegs b j r) (f : Fields b m (dst b j)) :
    let t := resultRegs (issued r) 4096 (dst b j) b
    let out := returned m pageLink (dst b (j+1))
    program.run b.ram loopPC ⟨r,m⟩ 14 = some (pageLink, ⟨t,out⟩) ∧
    LoopRegs b j t ∧ t.get 3 = r.get 3 ∧ t.get 10 = 1 ∧ t.get 11 = dst b j ∧
    Fields b out (dst b (j+1)) := by
  have sp : (issued r).get 2 = callerSP := h.sp
  obtain ⟨run, k, fields⟩ := allocate p (Request.pageRequest p more) f sp rfl rfl
  rw [p.advancePage more] at run fields
  have eq : jumpPc ((issued r).get 1) = pageLink := by
    change jumpPc pageLink = pageLink
    decide +kernel
  rw [eq] at run
  exact ⟨first (issue h m) run, h.keep (k.stack.trans sp) ((issueKeeps r).trans k.keeps),
    k.gp, k.some, k.data, fields⟩

end M0.Runtime.Allocation
