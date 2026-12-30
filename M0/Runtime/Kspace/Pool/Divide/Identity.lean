import M0.Runtime.Kspace.Pool.Divide.Claim
import M0.Runtime.FrameAllocator.ListId.Counter
import M0.Runtime.FrameAllocator.PushFront.Links

/-! Read the empty list header. A zero label requests an ID from the
global atomic counter. A previously assigned label is reused even
when the count has fallen back to zero. -/
namespace M0.Runtime.Kspace.Pool.Divide.Identity
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field)
open PushFront (withTag)
open Detach (Target)
open PadIntegral (Read load branch literal move)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

structure Ready (b : BootConfig) (s : State) (x : PAddr) (i : Nat) (old source base : PAddr) (cap : Nat) : Prop where
  list : s.regs.get 22 = Insertion.bucketVA base i
  cursor : s.regs.get 10 = Unused.cursor x
  counter : s.regs.get 26 = ListId.address
  bound : s.regs.get 8 = ListId.bound
  head : Word s.mem (field base i 0) 8 0
  label : Word s.mem (field base i 24) 8 old
  tag : Word s.mem (Slot.pa b x 7) 8 0
  count : Word s.mem ListId.counter 8 source
  table : Insertion.Table base cap
  small : i < cap
  safe : source.toNat < 2^63-1

def identity (old source : PAddr) := if old = 0 then source else old
def successor (old source : PAddr) := if old = 0 then source + 1 else source

def assign (base : PAddr) (i : Nat) (old source : PAddr) (m : Memory) :=
  if old = 0 then put (field base i 24) 8 source (put ListId.counter 8 (source+1) m) else m

def pick (src : Target) (old : PAddr) := if old = 0 then freshPC src else reusePC src

def loaded (s : State) (old : PAddr) := (s.set 12 old).set 11 0

def counted (s : State) (source : PAddr) : State :=
  ⟨(s.regs.set 11 0).set 12 source,put ListId.counter 8 (source+1) s.mem⟩

def checked (base : PAddr) (s : State) (i : Nat) (old source : PAddr) : State :=
  ⟨(s.regs.set 11 0).set 12 (identity old source),assign base i old source s.mem⟩

def result (base : PAddr) (b : BootConfig) (s : State) (x : PAddr) (i : Nat) (old source : PAddr) : State :=
  let t := checked base s i old source
  let r := ((t.regs.set 13 (Insertion.bucketVA base i+8)).set 14 8).set 12 (Insertion.bucketVA base i+8)
  ⟨r,withTag b x (identity old source) t.mem⟩

variable (src : Target) {base : PAddr} {cap : Nat} {b : BootConfig} {s : State} {x old source : PAddr} {i : Nat}

theorem labelRun (h : Ready b s x i old source base cap) :
    Early.run (labelPC src) s (label src) imageBank = some (pick src old,loaded s old) := by
  have tag : Read imageBank s.mem (Insertion.bucketVA base i+24) 8 old :=
    ⟨h.table.legalAt i h.small 24,h.label⟩
  have first : Read imageBank s.mem (Insertion.bucketVA base i+0) 8 0 :=
    ⟨h.table.legalAt i h.small 0,h.head⟩
  have zero : bcond .BEQ old 0 = decide (old = 0) := by rw [Bool.eq_iff_iff,bcond]; simp
  let freshTarget := freshPC src
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.label) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.label) (by kernel_rfl)
  all_goals
    erw [load (op := .ld) tag (congrArg (· + 24) h.list),
      load (op := .ld) first (by exact congrArg (· + 0) h.list),
      branch (dest := freshTarget) _ (by decide +kernel) (by exact zero) (by rfl)]
    simp only [decide_eq_true_eq]
    rfl

theorem freshRun (s : State) :
    Early.run (freshPC src) (loaded s 0) (fresh src) imageBank = some (amoPC src,(loaded s 0).set 12 1) := by
  cases src <;> kernel_rfl

theorem checkRun (h : Ready b s x i old source base cap) (empty : old = 0) :
    Early.run (checkPC src) (counted s source) (check src) imageBank =
      some (tagPC src,checked base s i old source) := by
  have cmp : bcond .BLTU ListId.bound source = false := by
    simp only [bcond,BitVec.ult_eq_decide,decide_eq_false_iff_not]
    change ¬ListId.bound.toNat < source.toNat
    have hi : ListId.bound.toNat = 2^63-2 := by decide +kernel
    have safe := h.safe
    omega
  have slot : Has s.mem (field base i 24) 8 := ⟨_,h.label⟩
  let fail := countFail src
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.check) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.check) (by kernel_rfl)
  all_goals
    unfold counted
    erw [branch (dest := fail) false (by decide +kernel)
        (by change bcond .BLTU (s.regs.get 8) source = false; rw [h.bound]; exact cmp) (by rfl),
      Segment.store (op := .sd) (h.table.legalAt i h.small 24) (slot.put _ _ _) source
        (by exact congrArg (· + 24) h.list)]
    simp only [checked,assign,identity,empty,ite_true]
    rfl

theorem reuseState (base : PAddr) (s : State) (i : Nat) (source : PAddr) (occupied : old ≠ 0) :
    loaded s old = checked base s i old source := by
  simp only [loaded,State.set,checked,identity,assign,occupied,ite_false]
  erw [RegMap.set_comm _ _ _ _ _ (by decide)]

def tagged (base : PAddr) (b : BootConfig) (s : State) (x : PAddr) (i : Nat) (old source : PAddr) : State :=
  let t := checked base s i old source
  ⟨t.regs,withTag b x (identity old source) t.mem⟩

theorem nextRun (h : Ready b s x i old source base cap) :
    Early.run (if old = 0 then tagNextPC src else reuseNextPC src) (tagged base b s x i old source)
      (if old = 0 then tagNext src else reuseNext src) imageBank =
      some (headPC src,result base b s x i old source) := by
  by_cases eq : old = 0
  · rw [ite_eq_left eq,ite_eq_left eq]
    let headTarget := headPC src
    cases src
    case' shared => apply Instruction.link (ops := rv_ops% Split.tagNext) (by kernel_rfl)
    case' hart => apply Instruction.link (ops := rv_ops% Hart.tagNext) (by kernel_rfl)
    all_goals
      unfold tagged checked
      erw [Steps.addi (Insertion.bucketVA base i+8) (by exact congrArg (· + 8) h.list),Steps.addi 8,
        move (Insertion.bucketVA base i+8),
        branch (dest := headTarget) true (by decide +kernel) (by rfl) (by rfl)]
      rfl
  rw [ite_eq_right eq,ite_eq_right eq]
  let nextTarget := nonemptyPC src
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.reuseNext) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.reuseNext) (by kernel_rfl)
  all_goals
    unfold tagged checked
    erw [Steps.addi (Insertion.bucketVA base i+8) (by exact congrArg (· + 8) h.list),Steps.addi 8,
      move (Insertion.bucketVA base i+8),
      branch (dest := nextTarget) false (by decide +kernel) (by rfl) (by rfl)]
    rfl

end M0.Runtime.Kspace.Pool.Divide.Identity
