import M0.Runtime.FrameAllocator.Insertion.Entry
import M0.Runtime.FrameAllocator.Probe.Spec
import M0.Runtime.FrameAllocator.Enlist.Read

/-! After choosing a nonmaximal bucket, both insert_chunk bodies
make the same get_slot call and inspect the buddy's list tag. -/
namespace M0.Runtime.FrameAllocator.Insertion.Inspect
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped Metadata Metadata.Borrow Allocation
open Probe (Keeps Different)

structure Code where
  locate : List Site
  status : List Site
  ptr : List Site
  tag : Row
  check : List Site

def locateOps (p : PAddr) : List Instruction :=
  [⟨p+124,p+126,.core (.simple (.addi 20 0 1))⟩,
   ⟨p+126,p+130,.core (.simple (.srli 10 9 6))⟩,
   ⟨p+130,p+132,.core (.simple (.slli 20 20 51))⟩,
   ⟨p+132,p+134,.core (.simple (.slli 10 10 12))⟩,
   ⟨p+134,p+136,.core (.simple (.add 10 10 20))⟩,
   ⟨p+136,p+140,.core (.xor 11 10 19)⟩,
   ⟨p+140,p+142,.core (.simple (.addi 10 2 16))⟩,
   ⟨p+142,p+146,.core (.simple (.auipc 1 (PcRel.hi20 (p+142) Resolve.entry)))⟩,
   ⟨p+146,p+150,.core (.jalr 1 1 (PcRel.lo12 (p+142) Resolve.entry))⟩]

def statusOps (p : PAddr) : List Instruction :=
  [⟨p+150,p+154,.load .lbu 10 2 16⟩,
   ⟨p+154,p+156,.core (.simple (.branch .BNE 10 0 134))⟩]

def ptrOps (p : PAddr) : List Instruction := [⟨p+156,p+158,.load .ld 10 2 24⟩]
def checkOps (p : PAddr) : List Instruction :=
  [⟨p+160,p+162,.load .ld 12 8 24⟩,
   ⟨p+162,p+164,.core (.simple (.branch .BEQ 12 0 8))⟩]

structure Linked (p : PAddr) (c : Code) : Prop where
  locate : c.locate.map Site.instruction = locateOps p
  status : c.status.map Site.instruction = statusOps p
  ptr : c.ptr.map Site.instruction = ptrOps p
  tag : c.tag.op.ast = .LOAD (56,.Regidx 10,.Regidx 11,false,8)
  loc : CodeRange (p+158) 4
  npc : c.tag.npc (p+158) = p+160
  check : c.check.map Site.instruction = checkOps p
  call : jumpPc (PcRel.upper (p+142) Resolve.entry +
    (PcRel.lo12 (p+142) Resolve.entry).signExtend 64) = Resolve.entry
  even : jumpPc (p+150) = p+150
  exit : (p+288).toNat % 2 = 0
  id : (p+170).toNat % 2 = 0

def active (b : BootConfig) (lo : PAddr) (k : Nat) :=
  !Resolve.below b (Buddy.buddyAddr lo k) && !Resolve.above b (Buddy.buddyAddr lo k)

def approach (c : Code) (b : BootConfig) (lo : PAddr) (k : Nat) :=
  c.locate ++ Resolve.trace b (Buddy.buddyAddr lo k) ++ c.status
def inspectRows (p : PAddr) (c : Code) := code c.ptr ++ [(p+158,c.tag)] ++ code c.check
def target (p : PAddr) (reached : Bool) (owner : PAddr) :=
  if reached then if owner = 0 then p+170 else p+164 else p+288

structure Inputs (s : State) (lo base sp : PAddr) (k : Nat) : Prop where
  ptr : s.regs.get 2 = sp
  cursor : s.regs.get 9 = Unused.cursor lo
  size : s.regs.get 19 = Buddy.size k
  list : s.regs.get 8 = bucketVA base k
  small : k < 32
  aligned : lo.toNat % 4096 = 0

structure Checked (s t : State) (base sp : PAddr) (k : Nat) (id owner : PAddr) (reached : Bool) : Prop where
  keeps : Keeps s t
  writes : Writes s.mem t.mem (physical (dst sp)) 16
  compared : reached = true →
    t.regs.get 8 = bucketVA base k ∧ t.regs.get 11 ≠ id ∧ t.regs.get 12 = owner

end M0.Runtime.FrameAllocator.Insertion.Inspect
