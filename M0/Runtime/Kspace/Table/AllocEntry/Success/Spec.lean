import M0.Runtime.Kspace.Table.AllocEntry.Result
import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Spec
import M0.Runtime.Kspace.Table.AllocEntry.Zero.Spec
import M0.Runtime.Kspace.Table.AllocEntry.EncodeChild.Spec
import M0.Runtime.Kspace.Table.AllocEntry.Install.Spec

/-! Interface between entry allocation and the rest of the constructor.
The allocator can take any successful path that restores its caller and
keeps the live frame, parent descriptor and active preemption counter.
The child and parent are separate, independently owned RAM pages. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Success
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Report (Word)
open PadIntegral (Read)

def Held (b : BootConfig) (root : PAddr) (d : Nat) (q : PAddr) (width : Nat) :=
  ((spill d).toNat ≤ q.toNat ∧ q.toNat + width ≤ initStackPA.toNat + initStackSize) ∨
  ((Slot.pa b root 0).toNat ≤ q.toNat ∧ q.toNat + width ≤ (Slot.pa b root 0).toNat + 64) ∨
  (q = physical KA.preemptInfo ∧ width = 4)

structure Preserved (b : BootConfig) (root : PAddr) (d : Nat) (m t : Memory) : Prop
    extends Shape m t where
  keep : ∀ {q width x}, Word m q width x → Held b root d q width → Word t q width x

structure Input (b : BootConfig) (s t : State) (root a : PAddr) (d i : Nat)
    (l : BitVec 8) (n : BitVec 16) : Prop where
  request : Claimed.Input b t a d l
  parent : Slot.Frame b root
  rootRegion : Memset.Region b.ram root 4096
  childRegion : Memset.Region b.ram a 4096
  distinct : a ≠ root
  lower : 16 ≤ d
  bound : i < 512
  caller : s.regs.get 2 = top d
  arg : t.regs.get 8 = top d + 8
  parentPtr : t.regs.get 20 = top d
  upper : Upper s.regs t.regs
  saved : Saved s.regs d t.mem
  frame : Read imageBank t.mem (top d) 8 (Slot.va root 0)
  index : Read imageBank t.mem (top d+24) 8 (Enter.ord i)
  count : Word t.mem (Slot.pa b root 0) 2 n
  parentLevel : Word t.mem (Slot.pa b root 0 + 3) 1 l
  shape : Shape s.mem t.mem
  keep : ∀ {q width x}, Word s.mem q width x → Protected b root d q width →
    Word t.mem q width x

/-- Exact machine write intervals in execution order. The allocator
has already returned when the first write occurs. The root and child
page contents are modelled separately by the block assertions. -/
structure Effect (b : BootConfig) (root a : PAddr) (d : Nat) (m t : Memory) : Prop where
  unlinked : Word t (Slot.pa b a 7) 8 0
  descriptor : ∃ l : BitVec 8, Word t (Slot.pa b root 0 + 3) 1 l ∧
    Word t (Slot.pa b a 0) 4 (Claimed.data l) ∧ Has t (Table.Claim.flag b a) 4
  edits : ∃ m₁ m₂ m₃ m₄ m₅ m₆,
    Writes m m₁ (Slot.pa b a 0) 64 ∧
    Writes m₁ m₂ (physical (Claimed.dest d)) 16 ∧
    Writes m₂ m₃ (Table.Claim.flag b a) 4 ∧
    Writes m₃ m₄ (physical (Claimed.dest d)) 16 ∧
    Writes m₄ m₅ (EncodeChild.start d) 16 ∧
    Writes m₅ m₆ (Install.copyAt d) 8 ∧
    Writes m₆ t (Slot.pa b root 0) 2

def prefixRows := Claimed.rows ++ Zero.rows
def suffixRows := EncodeChild.rows ++ (installRows ++ leaveRows)
def rows := prefixRows ++ suffixRows

def updated (f : Bytes) (i : Nat) (a : PAddr) := Install.updated f i (Encode.encoded a 0)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s t : State) (root a : PAddr) (d i : Nat)
    (n : BitVec 16) (f g : Bytes) : Binary.Contract GF where
  entry := allocReturn
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := iprop((t.own cpu ∗ block a 4096 g) ∗ block root 4096 f)
  post := iprop% ∃ u : State, ⌜Returned b s u root a d n ∧ Effect b root a d t.mem u.mem⌝ ∗ u.own cpu ∗
    block root 4096 (updated f i a) ∗ block a 4096 (fun _ => 0)

end M0.Runtime.Kspace.Table.AllocEntry.Success
