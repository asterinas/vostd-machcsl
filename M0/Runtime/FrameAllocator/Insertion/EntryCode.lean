import M0.Runtime.FrameAllocator.Insertion.Stack
import M0.Layout.PcRel

/-! The two monomorphizations have the same prologue. Panic
branches and the call to get_slot are relocated independently. -/
namespace M0.Runtime.FrameAllocator.Insertion.Entry
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped Metadata

structure Code where
  push : List Site
  setup : List Site
  shift : Row
  check : List Site
  resume : List Site
  badAlignment : BitVec 13
  badPointer : BitVec 13

def setupOps (p : PAddr) : List Instruction :=
  [⟨p+28,p+30,.core (.simple (.add 27 0 10))⟩,
   ⟨p+30,p+32,.core (.simple (.lui 10 1))⟩]

def checkOps (p : PAddr) (err : BitVec 13) : List Instruction :=
  [⟨p+36,p+40,.core (.simple (.addi 10 19 (-1)))⟩,
   ⟨p+40,p+42,.core (.simple (.and 10 10 11))⟩,
   ⟨p+42,p+44,.store .sd 2 10 16⟩,
   ⟨p+44,p+48,.core (.simple (.branch .BNE 10 0 err))⟩,
   ⟨p+48,p+50,.core (.simple (.add 18 0 12))⟩,
   ⟨p+50,p+52,.core (.simple (.addi 10 2 16))⟩,
   ⟨p+52,p+56,.core (.simple (.auipc 1 (PcRel.hi20 (p+52) Resolve.entry)))⟩,
   ⟨p+56,p+60,.core (.jalr 1 1 (PcRel.lo12 (p+52) Resolve.entry))⟩]

def resumeOps (p : PAddr) (err : BitVec 13) : List Instruction :=
  [⟨p+60,p+64,.load .lbu 10 2 16⟩,
   ⟨p+64,p+68,.core (.simple (.branch .BNE 10 0 err))⟩,
   ⟨p+68,p+70,.load .ld 9 2 24⟩,
   ⟨p+70,p+74,.core (.simple (.addi 11 9 40))⟩,
   ⟨p+74,p+76,.core (.simple (.addi 12 0 (-1)))⟩]

structure Linked (p : PAddr) (c : Code) : Prop where
  push : c.push.map Site.instruction = Callee.Frame.pushOps 192 p
  setup : c.setup.map Site.instruction = setupOps p
  shift : c.shift.op.ast = .RTYPE (.Regidx 12,.Regidx 10,.Regidx 19,.SLL)
  loc : CodeRange (p+32) 4
  npc : c.shift.npc (p+32) = p+32+4
  check : c.check.map Site.instruction = checkOps p c.badAlignment
  resume : c.resume.map Site.instruction = resumeOps p c.badPointer
  badAlignment : (p+44+c.badAlignment.signExtend 64).toNat % 2 = 0
  badPointer : (p+64+c.badPointer.signExtend 64).toNat % 2 = 0
  call : jumpPc (PcRel.upper (p+52) Resolve.entry +
    (PcRel.lo12 (p+52) Resolve.entry).signExtend 64) = Resolve.entry
  even : jumpPc (p+60) = p+60

def after (c : Code) := c.check ++ Resolve.sites false false ++ c.resume
def rows (p : PAddr) (c : Code) := code (c.push ++ c.setup) ++ [(p+32,c.shift)] ++ code (after c)

end M0.Runtime.FrameAllocator.Insertion.Entry
