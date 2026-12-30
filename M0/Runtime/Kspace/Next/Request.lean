import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.Metadata.Steps
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! The allocator prologue starts at the linked allocator method and
takes the one-page branch with interrupts masked. Stack placement,
caller registers, return address and CPU-local base are all parameters. -/
namespace M0.Runtime.Kspace.Next.Request
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open PadIntegral (core move branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def rows := code allocate ++ csrRows ++ code after
def frame (r : RegMap) := r.get 2 + (-48)
def save (r : RegMap) := r.set 2 (frame r)
def spills (r : RegMap) := assignments (save r) allocSave
def atCsr (s : State) : State := ⟨(save s.regs).set 8 4096,install s.mem (spills s.regs)⟩

def result (r : RegMap) :=
  let q := ((((save r).set 8 4096).set 9 0).set 10 4096).set 18 (r.get 3)
  let q := (q.set 10 (PcRel.upper (rv_next% locatePC [1]) KA.cpuLocal)).set 12
    (PcRel.upper (rv_next% locatePC [2]) cacheSlot)
  let q := ((q.set 10 KA.cpuLocal).set 12 cacheSlot).set 12 (cacheSlot-KA.cpuLocal)
  q.set 18 (cache r)

structure Post (s t : State) : Prop where
  sp : t.regs.get 2 = frame s.regs
  size : t.regs.get 8 = 4096
  sie : t.regs.get 9 = 0
  address : t.regs.get 18 = cache s.regs
  keeps : ∀ k : BitVec 5, k ∉ [2,8,9,10,12,18] → t.regs.get k = s.regs.get k
  mem : t.mem = install s.mem (spills s.regs)

private def ops : List Instruction :=
  ⟨allocator,(rv_next% allocator [1]),.core (.simple (.addi 2 2 0xfd0))⟩ ::
    (storeOps (rv_next% allocator [1]) allocSave ++
      [⟨(rv_next% allocator [6]),csrPC,.core (.simple (.add 8 0 12))⟩])

variable {s : State}

theorem firstRun (size : s.regs.get 12 = 4096) (store : CanStore s.mem (spills s.regs)) :
    Early.run allocator s allocate imageBank = some (csrPC,atCsr s) := by
  apply Instruction.link (ops := ops) (by kernel_rfl)
  unfold ops
  unfold spills save at store
  erw [PadIntegral.adjust (frame s.regs) (by rfl),push store,move 4096 (by exact size)]
  kernel_rfl

theorem afterRun (align : s.regs.get 11 ≤ 4096) :
    Early.run testPC ((atCsr s).set 9 0) after imageBank =
      some (exitPC,⟨result s.regs,install s.mem (spills s.regs)⟩) := by
  have cmp : bcond .BGEU 4096 (s.regs.get 11) = true := by
    simp only [bcond,Bool.not_eq_true',BitVec.ult_eq_decide,decide_eq_false_iff_not]
    exact Nat.not_lt_of_ge align
  apply Instruction.link (ops := rv_ops% after) (by kernel_rfl)
  erw [core 10 4096,branch (dest := locatePC) true (by decide +kernel) (by exact cmp)
      (by kernel_rfl),move (s.regs.get 3),core 10 (PcRel.upper (rv_next% locatePC [1]) KA.cpuLocal),
    core 12 (PcRel.upper (rv_next% locatePC [2]) cacheSlot),core 10 KA.cpuLocal,core 12 cacheSlot,
    Steps.sub (cacheSlot-KA.cpuLocal),Segment.add (cache s.regs)]
  kernel_rfl

theorem post (s : State) : Post s ⟨result s.regs,install s.mem (spills s.regs)⟩ := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,f⟩ := hk
  simp only [result,save,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right d,ite_eq_right e,ite_eq_right f]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}

theorem run (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (align : s.regs.get 11 ≤ 4096) (size : s.regs.get 12 = 4096)
    (store : CanStore s.mem (spills s.regs)) :
    ∃ t, Binary.path phys K cpu cfg allocator (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t := by
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (firstRun size store)
  have off : Binary.path phys K cpu cfg csrPC ((atCsr s).own cpu) csrRows testPC
      (((atCsr s).set 9 0).own cpu) :=
    M0.Runtime.Atomic.statusBranchWith cpu hc access (atCsr s) csrPC 9 .BEQ 8
      csrRows[0].2 csrRows[1].2 csrRows[2].2
  have rest := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (afterRun align)
  exact ⟨_,(start.append off).append rest,post s⟩

end M0.Runtime.Kspace.Next.Request
