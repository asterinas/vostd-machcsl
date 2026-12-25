import M0.Switch

/-! Checked ELF fetch windows for the first Rust function, `riscv_boot`.
These rows include only the path taken with SIE clear, a live serial
port, and an initially free console lock. Each compressed instruction
records the whole four-byte window fetched by the model. -/

namespace M0.Rust

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def entry : Addr := 0xffffffff802605de
def serialPA : Addr := 0x8028b378
def serialVA : Addr := 0xffffffff8028b378
def stackVA : Addr := 0xffffffff80244f80
def firstCall : Addr := 0xffffffff80260650
def afterPrint : Addr := 0xffffffff802606f2

def prologueRows : Switch.Code :=
  [(0xffffffff802605de, short 0xfc867119 (.C_ADDI16SP 0x38) (.addi 2 2 0xf80)),
   (0xffffffff802605e0, short 0x862efc86 (.C_SDSP (15, .Regidx 1))
     (.explicit (.STORE (120, .Regidx 1, .Regidx 2, 8)))),
   (0xffffffff802605e2, short 0x86aa862e (.C_MV (.Regidx 12, .Regidx 11)) (.add 12 0 11)),
   (0xffffffff802605e4, short 0xb51786aa (.C_MV (.Regidx 13, .Regidx 10)) (.add 13 0 10)),
   (0xffffffff802605e6, base 0x0002b517 (.auipc 10 0x2b)),
   (0xffffffff802605ea, short 0x0713e02e (.C_SDSP (0, .Regidx 11)) (.sd 2 11)),
   (0xffffffff802605ec, base 0xd9250713 (.addi 14 10 0xd92))]

def serialRows : Switch.Code :=
  [(0xffffffff802605f0, base 0x00070503 (.explicit (.LOAD (0, .Regidx 14, .Regidx 10, false, 1)))),
   (0xffffffff802605f4, short 0x000f4589 (.C_LI (2, .Regidx 11)) (.addi 11 0 2)),
   (0xffffffff802605f6, base 0x0230000f (.explicit (.FENCE (0, 2, 3, .Regidx 0, .Regidx 0)))),
   (0xffffffff802605fa, base 0x10b51463 (.branch .BNE 10 11 0x108)),
   (0xffffffff802605fe, base 0x100027f3 (.explicit (.CSRReg (0x100, .Regidx 0, .Regidx 15, .CSRRS)))),
   (0xffffffff80260602, short 0xc7818b89 (.C_ANDI (2, .Cregidx 7))
     (.explicit (.ITYPE (2, .Regidx 15, .Regidx 15, .ANDI)))),
   (0xffffffff80260604, short 0x4509c781 (.C_BEQZ (4, .Cregidx 7)) (.branch .BEQ 15 0 8))]

def maskRows : Switch.Code :=
  [(0xffffffff8026060c, base 0x00170593 (.addi 11 14 1)),
   (0xffffffff80260610, base 0x0035f513 (.explicit (.ITYPE (3, .Regidx 11, .Regidx 10, .ANDI)))),
   (0xffffffff80260614, short 0x4805050e (.C_SLLI (3, .Regidx 10)) (.slli 10 10 3)),
   (0xffffffff80260616, short 0x99f14805 (.C_LI (1, .Regidx 16)) (.addi 16 0 1)),
   (0xffffffff80260618, short 0x183b99f1 (.C_ANDI (0x3c, .Cregidx 3))
     (.explicit (.ITYPE (0xffc, .Regidx 11, .Regidx 11, .ANDI)))),
   (0xffffffff8026061a, base 0x00a8183b (.explicit (.RTYPEW (.Regidx 10, .Regidx 16, .Regidx 16, .SLLW))))]

def lockRows : Switch.Code :=
  [(0xffffffff8026061e, base 0x4505a8af
      (.explicit (.AMO (.AMOOR, true, false, .Regidx 16, .Regidx 11, 4, .Regidx 17)))),
   (0xffffffff80260622, base 0x00a8d8bb (.explicit (.RTYPEW (.Regidx 10, .Regidx 17, .Regidx 17, .SRLW)))),
   (0xffffffff80260626, base 0x0ff8f893 (.explicit (.ITYPE (0xff, .Regidx 17, .Regidx 17, .ANDI)))),
   (0xffffffff8026062a, base 0x00088c63 (.branch .BEQ 17 0 0x18)),
   (0xffffffff80260642, base 0x444248b7 (.lui 17 0x44424)),
   (0xffffffff80260646, base 0x34e88893 (.addi 17 17 0x34e)),
   (0xffffffff8026064a, short 0x05134809 (.C_LI (2, .Regidx 16)) (.addi 16 0 2)),
   (0xffffffff8026064c, base 0x04500513 (.addi 10 0 0x45))]

def entryRows : Switch.Code := prologueRows ++ serialRows ++ maskRows ++ lockRows

theorem entry_count : entryRows.length = 28 := by decide +kernel

def releaseRows : Switch.Code :=
  [(0xffffffff802606f2, base 0x0310000f (.explicit (.FENCE (0, 3, 1, .Regidx 0, .Regidx 0)))),
   (0xffffffff802606f6, base 0x000700a3 (.explicit (.STORE (1, .Regidx 0, .Regidx 14, 1)))),
   (0xffffffff802606fa, short 0x4509c781 (.C_BEQZ (4, .Cregidx 7)) (.branch .BEQ 15 0 8))]

def callRows : Switch.Code :=
  [(0xffffffff80260702, short 0xb597557d (.C_LI (0x3f, .Regidx 10)) (.addi 10 0 0xfff)),
   (0xffffffff80260704, base 0x0002b597 (.auipc 11 0x2b)),
   (0xffffffff80260708, short 0xae23153e (.C_SLLI (47, .Regidx 10)) (.slli 10 10 47)),
   (0xffffffff8026070a, base 0xc8d5ae23 (.explicit (.STORE (0xc9c, .Regidx 13, .Regidx 11, 4)))),
   (0xffffffff8026070e, base 0x00a605b3 (.add 11 12 10)),
   (0xffffffff80260712, short 0x20970088 (.C_ADDI4SPN (.Cregidx 2, 16)) (.addi 10 2 64)),
   (0xffffffff80260714, base 0x00012097 (.auipc 1 0x12)),
   (0xffffffff80260718, base 0x38e080e7 (.explicit (.JALR (0x38e, .Regidx 1, .Regidx 1))))]

def afterRows : Switch.Code := releaseRows ++ callRows

theorem after_count : afterRows.length = 11 := by decide +kernel

end M0.Rust
