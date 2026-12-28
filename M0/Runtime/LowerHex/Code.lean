import M0.Runtime.LowerHex.Spec
import M0.Runtime.Early.EarlySchedule

/-! The relative block layout and the three PC-relative relocations in
LowerHex. Relocations refer to the AUIPC instruction's own PC. -/
namespace M0.Runtime.LowerHex
open MachCSL M0.Early M0.Mapped

structure Ref where
  hi : BitVec 20
  lo : BitVec 12

def Ref.upper (a : Ref) (pc : PAddr) := pc + BitVec.signExtend 64 (a.hi ++ 0#12)
def Ref.addr (a : Ref) (pc : PAddr) := a.upper pc + BitVec.signExtend 64 a.lo

structure Code where
  setup : List Site
  loop : List Site
  call : List Site
  lut : Ref
  text : Ref
  callee : Ref

def Code.sites (c : Code) := c.setup ++ (c.loop ++ c.call)

def enter (p : PAddr) (a : Ref) : List Instruction :=
  [⟨p,p+4,.core (.simple (.auipc 12 a.hi))⟩,
   ⟨p+4,p+8,.core (.simple (.addi 11 2 23))⟩,
   ⟨p+8,p+12,.core (.simple (.addi 12 12 a.lo))⟩]

def body (p : PAddr) : List Instruction :=
  [⟨p+12,p+16,.core (.andi 13 10 15)⟩,
   ⟨p+16,p+18,.core (.simple (.srli 10 10 4))⟩,
   ⟨p+18,p+20,.core (.simple (.add 13 13 12))⟩,
   ⟨p+20,p+24,.load .lbu 13 13 0⟩,
   ⟨p+24,p+28,.store .sb 11 13 0⟩,
   ⟨p+28,p+30,.core (.simple (.addi 15 15 1))⟩,
   ⟨p+30,p+32,.core (.simple (.addi 11 11 0xfff))⟩,
   ⟨p+32,p+34,.core (.simple (.branch .BNE 10 0 0x1fec))⟩]

def invoke (p : PAddr) (text callee : Ref) : List Instruction :=
  [⟨p+34,p+36,.core (.simple (.addi 10 2 8))⟩,
   ⟨p+36,p+38,.core (.simple (.sub 10 10 15))⟩,
   ⟨p+38,p+42,.core (.simple (.addi 14 10 16))⟩,
   ⟨p+42,p+46,.core (.simple (.auipc 10 text.hi))⟩,
   ⟨p+46,p+48,.core (.simple (.addi 11 0 1))⟩,
   ⟨p+48,p+50,.core (.simple (.addi 13 0 2))⟩,
   ⟨p+50,p+54,.core (.simple (.addi 12 10 text.lo))⟩,
   ⟨p+54,p+56,.core (.simple (.add 10 0 16))⟩,
   ⟨p+56,p+60,.core (.simple (.auipc 1 callee.hi))⟩,
   ⟨p+60,p+64,.core (.jalr 1 1 callee.lo)⟩]

structure Linked (l : Layout) (c : Code) : Prop where
  setup : c.setup.map Site.instruction = enter l.entry c.lut
  loop : c.loop.map Site.instruction = body l.entry
  call : c.call.map Site.instruction = invoke l.entry c.text c.callee
  even : (l.entry+12).toNat % 2 = 0
  table : c.lut.addr l.entry = l.table
  text : c.text.addr (l.entry+42) = l.prefixAddr
  callee : jumpPc (c.callee.addr (l.entry+56)) = l.pad

end M0.Runtime.LowerHex
