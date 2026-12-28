import M0.Runtime.PadIntegral.Spec

/-! Relative instruction shapes of the fast path. The return from the
prefix helper is indirect and must agree with the caller's next PC. -/
namespace M0.Runtime.PadIntegral
open MachCSL M0.Early M0.Mapped

structure Code where
  enter : List Site
  call : List Site
  helper : List Site
  finish : List Site

def Code.sites (c : Code) := c.enter ++ (c.call ++ (c.helper ++ c.finish))

def enter (l : Layout) : List Instruction :=
  let p := l.entry
  [⟨p,p+2,.core (.simple (.addi 2 2 0xf80))⟩,
   ⟨p+2,p+4,.store .sd 2 1 120⟩,
   ⟨p+4,p+6,.store .sd 2 8 112⟩,
   ⟨p+6,p+8,.store .sd 2 9 104⟩,
   ⟨p+8,p+0xa,.store .sd 2 18 96⟩,
   ⟨p+0xa,p+0xc,.store .sd 2 19 88⟩,
   ⟨p+0xc,p+0xe,.store .sd 2 20 80⟩,
   ⟨p+0xe,p+0x10,.store .sd 2 21 72⟩,
   ⟨p+0x10,p+0x12,.store .sd 2 22 64⟩,
   ⟨p+0x12,p+0x14,.store .sd 2 23 56⟩,
   ⟨p+0x14,p+0x16,.store .sd 2 24 48⟩,
   ⟨p+0x16,p+0x18,.store .sd 2 25 40⟩,
   ⟨p+0x18,p+0x1a,.store .sd 2 26 32⟩,
   ⟨p+0x1a,p+0x1c,.store .sd 2 27 24⟩,
   ⟨p+0x1c,p+0x1e,.core (.simple (.add 8 0 15))⟩,
   ⟨p+0x1e,p+0x20,.core (.simple (.add 9 0 14))⟩,
   ⟨p+0x20,p+0x22,.core (.simple (.add 19 0 13))⟩,
   ⟨p+0x22,p+0x24,.core (.simple (.add 20 0 12))⟩,
   ⟨p+0x24,p+0x26,.core (.simple (.add 18 0 10))⟩,
   ⟨p+0x26,p+0x28,.core (.simple (.branch .BEQ 11 0 0x86))⟩,
   ⟨p+0x28,p+0x2c,.load .lw 22 18 16⟩,
   ⟨p+0x2c,p+0x30,.core (.simple (.slli 10 22 0x2a))⟩,
   ⟨p+0x30,p+0x32,.core (.simple (.srli 10 10 63))⟩,
   ⟨p+0x32,p+0x36,.core (.simple (.addi 11 10 0xfff))⟩,
   ⟨p+0x36,p+0x3a,.core (.simple (.ori 21 11 0x2b))⟩,
   ⟨p+0x3a,p+0x3e,.core (.simple (.add 24 8 10))⟩,
   ⟨p+0x3e,p+0x42,.core (.simple (.slli 10 22 0x28))⟩,
   ⟨p+0x42,p+0x46,.core (.simple (.branch .BGE 10 0 0x7e))⟩]

def call (l : Layout) : List Instruction :=
  let p := l.entry
  [⟨p+0xc0,p+0xc2,.core (.simple (.addi 20 0 0))⟩,
   ⟨p+0xc2,p+0xc6,.load .lhu 26 18 20⟩,
   ⟨p+0xc6,p+0xca,.core (.simple (.branch .BLTU 24 26 0x1fb2))⟩,
   ⟨p+0xca,p+0xce,.load .ld 22 18 0⟩,
   ⟨p+0xce,p+0xd2,.load .ld 18 18 8⟩,
   ⟨p+0xd2,p+0xd4,.core (.simple (.add 10 0 22))⟩,
   ⟨p+0xd4,p+0xd6,.core (.simple (.add 11 0 18))⟩,
   ⟨p+0xd6,p+0xd8,.core (.simple (.add 12 0 21))⟩,
   ⟨p+0xd8,p+0xda,.core (.simple (.add 13 0 20))⟩,
   ⟨p+0xda,p+0xdc,.core (.simple (.add 14 0 19))⟩,
   ⟨p+0xdc,p+0xe0,.core (.simple (.auipc 1 l.callee.hi))⟩,
   ⟨p+0xe0,p+0xe4,.core (.jalr 1 1 l.callee.lo)⟩]

def helper (l : Layout) : List Instruction :=
  let h := l.helper
  [⟨h,h+2,.core (.simple (.addi 2 2 0xfd0))⟩,
   ⟨h+2,h+4,.store .sd 2 1 40⟩,
   ⟨h+4,h+6,.store .sd 2 8 32⟩,
   ⟨h+6,h+8,.store .sd 2 9 24⟩,
   ⟨h+8,h+0xa,.store .sd 2 18 16⟩,
   ⟨h+0xa,h+0xc,.store .sd 2 19 8⟩,
   ⟨h+0xc,h+0xe,.core (.simple (.add 8 0 14))⟩,
   ⟨h+0xe,h+0x10,.core (.simple (.add 9 0 13))⟩,
   ⟨h+0x10,h+0x12,.core (.simple (.add 18 0 11))⟩,
   ⟨h+0x12,h+0x14,.core (.simple (.addi 11 0 0xfff))⟩,
   ⟨h+0x14,h+0x16,.core (.simple (.add 19 0 10))⟩,
   ⟨h+0x16,h+0x1a,.core (.simple (.branch .BEQ 12 11 0x14))⟩,
   ⟨h+0x2a,h+0x2c,.core (.simple (.branch .BEQ 9 0 0x1a))⟩,
   ⟨h+0x44,h+0x46,.core (.simple (.addi 10 0 0))⟩,
   ⟨h+0x46,h+0x48,.load .ld 1 2 40⟩,
   ⟨h+0x48,h+0x4a,.load .ld 8 2 32⟩,
   ⟨h+0x4a,h+0x4c,.load .ld 9 2 24⟩,
   ⟨h+0x4c,h+0x4e,.load .ld 18 2 16⟩,
   ⟨h+0x4e,h+0x50,.load .ld 19 2 8⟩,
   ⟨h+0x50,h+0x52,.core (.simple (.addi 2 2 0x30))⟩,
   ⟨h+0x52,h+0x54,.core (.jalr 0 1 0)⟩]

def finish (l : Layout) : List Instruction :=
  let p := l.entry
  [⟨p+0xe4,p+0xe6,.core (.simple (.branch .BEQ 10 0 0xa4))⟩,
   ⟨p+0x188,p+0x18c,.load .ld 6 18 24⟩,
   ⟨p+0x18c,p+0x18e,.core (.simple (.add 10 0 22))⟩,
   ⟨p+0x18e,p+0x190,.core (.simple (.add 11 0 9))⟩,
   ⟨p+0x190,p+0x192,.core (.simple (.add 12 0 8))⟩,
   ⟨p+0x192,p+0x194,.load .ld 1 2 120⟩,
   ⟨p+0x194,p+0x196,.load .ld 8 2 112⟩,
   ⟨p+0x196,p+0x198,.load .ld 9 2 104⟩,
   ⟨p+0x198,p+0x19a,.load .ld 18 2 96⟩,
   ⟨p+0x19a,p+0x19c,.load .ld 19 2 88⟩,
   ⟨p+0x19c,p+0x19e,.load .ld 20 2 80⟩,
   ⟨p+0x19e,p+0x1a0,.load .ld 21 2 72⟩,
   ⟨p+0x1a0,p+0x1a2,.load .ld 22 2 64⟩,
   ⟨p+0x1a2,p+0x1a4,.load .ld 23 2 56⟩,
   ⟨p+0x1a4,p+0x1a6,.load .ld 24 2 48⟩,
   ⟨p+0x1a6,p+0x1a8,.load .ld 25 2 40⟩,
   ⟨p+0x1a8,p+0x1aa,.load .ld 26 2 32⟩,
   ⟨p+0x1aa,p+0x1ac,.load .ld 27 2 24⟩,
   ⟨p+0x1ac,p+0x1ae,.core (.simple (.addi 2 2 0x80))⟩,
   ⟨p+0x1ae,p+0x1b0,.core (.jalr 0 6 0)⟩]

structure Linked (l : Layout) (c : Code) : Prop where
  enter : c.enter.map Site.instruction = PadIntegral.enter l
  call : c.call.map Site.instruction = PadIntegral.call l
  helper : c.helper.map Site.instruction = PadIntegral.helper l
  finish : c.finish.map Site.instruction = PadIntegral.finish l
  sign : (l.entry+0xac).toNat % 2 = 0
  fast : (l.entry+0xc0).toNat % 2 = 0
  pad : (l.entry+0x78).toNat % 2 = 0
  callee : jumpPc (l.callee.addr (l.entry+0xdc)) = l.helper
  skipSign : (l.helper+0x2a).toNat % 2 = 0
  skipText : (l.helper+0x44).toNat % 2 = 0
  back : jumpPc (l.entry+0xe4) = l.entry+0xe4
  tailCall : (l.entry+0x188).toNat % 2 = 0
  dispatch : jumpPc l.writer = l.writer

end M0.Runtime.PadIntegral
