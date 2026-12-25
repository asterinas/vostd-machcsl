import M0.RustFdtRead

/-! The successful path of the linked `Fdt::from_ptr`. The move lists
reuse verified load and ALU rules. All rows retain a separate physical
ELF check at the time of instantiation. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def nonnullRows : Switch.Code :=
  [(0xffffffff80272aa2, base 0x20058163 (.branch .BEQ 11 0 0x202))]

def sizeMoves : List Move :=
  [fbase 0x0065c603 12 (.byte true 6),
   fbase 0x00758683 13 (.byte false 7),
   fbase 0x0045c703 14 (.byte true 4),
   fbase 0x0055c783 15 (.byte true 5),
   fbase 0x0ff6f693 13 (.andi 13 255),
   fshort 0x07c20622 (.C_SLLI (8, .Regidx 12)) 12 (.slli 12 8),
   fshort 0x171b07c2 (.C_SLLI (16, .Regidx 15)) 15 (.slli 15 16),
   fbase 0x0187171b 14 (.slliw 14 24),
   fshort 0x8f5d8e55 (.C_OR (.Cregidx 4, .Cregidx 5)) 12 (.or 12 13),
   fshort 0x8e598f5d (.C_OR (.Cregidx 6, .Cregidx 7)) 14 (.or 14 15),
   fshort 0x46918e59 (.C_OR (.Cregidx 4, .Cregidx 6)) 12 (.or 12 14)]

def boundRows : Switch.Code :=
  [(0xffffffff80272ac8, short 0x67634691 (.C_LI (4, .Regidx 13)) (.addi 13 0 4)),
   (0xffffffff80272aca, base 0x1cd66763 (.branch .BLTU 12 13 0x1ce)),
   (0xffffffff80272ace, short 0x646346b1 (.C_LI (12, .Regidx 13)) (.addi 13 0 12)),
   (0xffffffff80272ad0, base 0x1cd66463 (.branch .BLTU 12 13 0x1c8)),
   (0xffffffff80272ad4, short 0x616346c1 (.C_LI (16, .Regidx 13)) (.addi 13 0 16)),
   (0xffffffff80272ad6, base 0x1cd66163 (.branch .BLTU 12 13 0x1c2)),
   (0xffffffff80272ada, short 0x6e6346d1 (.C_LI (20, .Regidx 13)) (.addi 13 0 20)),
   (0xffffffff80272adc, base 0x1ad66e63 (.branch .BLTU 12 13 0x1bc)),
   (0xffffffff80272ae0, short 0x6b6346e1 (.C_LI (24, .Regidx 13)) (.addi 13 0 24)),
   (0xffffffff80272ae2, base 0x1ad66b63 (.branch .BLTU 12 13 0x1b6)),
   (0xffffffff80272ae6, short 0x686346f1 (.C_LI (28, .Regidx 13)) (.addi 13 0 28)),
   (0xffffffff80272ae8, base 0x1ad66863 (.branch .BLTU 12 13 0x1b0)),
   (0xffffffff80272aec, base 0x02000693 (.addi 13 0 32)),
   (0xffffffff80272af0, base 0x1ad66463 (.branch .BLTU 12 13 0x1a8)),
   (0xffffffff80272af4, base 0x02800693 (.addi 13 0 40)),
   (0xffffffff80272af8, base 0x1ad66063 (.branch .BLTU 12 13 0x1a0))]

def magicMoves : List Move :=
  [fbase 0x0015c683 13 (.byte true 1),
   fbase 0x0005c703 14 (.byte true 0),
   fbase 0x0025c783 15 (.byte true 2),
   fbase 0x0035c803 16 (.byte true 3),
   fbase 0x0086969b 13 (.slliw 13 8),
   fshort 0x971b8ed9 (.C_OR (.Cregidx 5, .Cregidx 6)) 13 (.or 13 14),
   fbase 0x0107971b 14 (.slliw 15 16),
   fbase 0x0188179b 15 (.slliw 16 24),
   fshort 0x17b78f5d (.C_OR (.Cregidx 6, .Cregidx 7)) 14 (.or 14 15),
   fbase 0xedfe17b7 15 (.lui 974817),
   fshort 0x87138ed9 (.C_OR (.Cregidx 5, .Cregidx 6)) 13 (.or 13 14),
   fbase 0xdd078713 14 (.addi 15 3536)]

def magicRows : Switch.Code :=
  [(0xffffffff80272b26, base 0x18e69563 (.branch .BNE 13 14 0x18a))]

def saveRows : Switch.Code :=
  [(0xffffffff80272b2a, short 0xe4221141 (.C_ADDI (48, .Regidx 2)) (.addi 2 2 4080)),
   (0xffffffff80272b2c, short 0xe026e422 (.C_SDSP (1, .Regidx 8))
     (.explicit (.STORE (8, .Regidx 8, .Regidx 2, 8)))),
   (0xffffffff80272b2e, short 0xc683e026 (.C_SDSP (0, .Regidx 9))
     (.explicit (.STORE (0, .Regidx 9, .Regidx 2, 8))))]

def bodyMoves : List Move :=
  [fbase 0x00a5c683 13 (.byte true 10),
   fbase 0x00b58703 14 (.byte false 11),
   fbase 0x0085c783 15 (.byte true 8),
   fbase 0x0095c803 16 (.byte true 9),
   fbase 0x00c5c883 17 (.byte true 12),
   fbase 0x00d5c283 5 (.byte true 13),
   fbase 0x00e5c303 6 (.byte true 14),
   fbase 0x00f58383 7 (.byte false 15),
   fbase 0x0ff77713 14 (.andi 14 255),
   fshort 0x084206a2 (.C_SLLI (8, .Regidx 13)) 13 (.slli 13 8),
   fshort 0x07e20842 (.C_SLLI (16, .Regidx 16)) 16 (.slli 16 16),
   fshort 0x8ed907e2 (.C_SLLI (24, .Regidx 15)) 15 (.slli 15 24),
   fshort 0xe7338ed9 (.C_OR (.Cregidx 5, .Cregidx 6)) 13 (.or 13 14),
   fbase 0x0107e733 14 (.or 15 16),
   fbase 0x0ff3f793 15 (.andi 7 255),
   fshort 0x02c20322 (.C_SLLI (8, .Regidx 6)) 6 (.slli 6 8),
   fshort 0x08e202c2 (.C_SLLI (16, .Regidx 5)) 5 (.slli 5 16),
   fshort 0x67b308e2 (.C_SLLI (24, .Regidx 17)) 17 (.slli 17 24),
   fbase 0x00f367b3 15 (.or 6 15),
   fbase 0x0058e833 16 (.or 17 5),
   fbase 0x0105c883 17 (.byte true 16),
   fbase 0x0115c283 5 (.byte true 17),
   fbase 0x0125c303 6 (.byte true 18),
   fbase 0x01358383 7 (.byte false 19),
   fshort 0x67338ed9 (.C_OR (.Cregidx 5, .Cregidx 6)) 13 (.or 13 14),
   fbase 0x00f86733 14 (.or 16 15),
   fbase 0x0145c783 15 (.byte true 20),
   fbase 0x0155c803 16 (.byte true 21),
   fbase 0x0165ce03 28 (.byte true 22),
   fbase 0x01758e83 29 (.byte false 23),
   fbase 0x0ff3f393 7 (.andi 7 255),
   fshort 0x02c20322 (.C_SLLI (8, .Regidx 6)) 6 (.slli 6 8),
   fshort 0x08e202c2 (.C_SLLI (16, .Regidx 5)) 5 (.slli 5 16),
   fshort 0x633308e2 (.C_SLLI (24, .Regidx 17)) 17 (.slli 17 24),
   fbase 0x00736333 6 (.or 6 7),
   fbase 0x0058e8b3 17 (.or 17 5),
   fbase 0x0ffef293 5 (.andi 29 255),
   fshort 0x08420e22 (.C_SLLI (8, .Regidx 28)) 28 (.slli 28 8),
   fshort 0x07e20842 (.C_SLLI (16, .Regidx 16)) 16 (.slli 16 16),
   fshort 0x62b307e2 (.C_SLLI (24, .Regidx 15)) 15 (.slli 15 24),
   fbase 0x005e62b3 5 (.or 28 5),
   fbase 0x0107e833 16 (.or 15 16),
   fbase 0x0185c383 7 (.byte true 24),
   fbase 0x0195ce03 28 (.byte true 25),
   fbase 0x01a5ce83 29 (.byte true 26),
   fbase 0x01b58f03 30 (.byte false 27),
   fbase 0x0068e7b3 15 (.or 17 6),
   fbase 0x00586833 16 (.or 16 5),
   fbase 0x01c5c883 17 (.byte true 28),
   fbase 0x01d5c283 5 (.byte true 29),
   fbase 0x01e5c303 6 (.byte true 30),
   fbase 0x01f58f83 31 (.byte false 31),
   fbase 0x0fff7f13 30 (.andi 30 255),
   fshort 0x0e420ea2 (.C_SLLI (8, .Regidx 29)) 29 (.slli 29 8),
   fshort 0x03e20e42 (.C_SLLI (16, .Regidx 28)) 28 (.slli 28 16),
   fshort 0xeeb303e2 (.C_SLLI (24, .Regidx 7)) 7 (.slli 7 24),
   fbase 0x01eeeeb3 29 (.or 29 30),
   fbase 0x01c3e3b3 7 (.or 7 28),
   fbase 0x0ffffe13 28 (.andi 31 255),
   fshort 0x02c20322 (.C_SLLI (8, .Regidx 6)) 6 (.slli 6 8),
   fshort 0x08e202c2 (.C_SLLI (16, .Regidx 5)) 5 (.slli 5 16),
   fshort 0x633308e2 (.C_SLLI (24, .Regidx 17)) 17 (.slli 17 24),
   fbase 0x01c36333 6 (.or 6 28),
   fbase 0x0058e8b3 17 (.or 17 5),
   fbase 0x0245c283 5 (.byte true 36),
   fbase 0x0255ce03 28 (.byte true 37),
   fbase 0x0265cf03 30 (.byte true 38),
   fbase 0x02758f83 31 (.byte false 39),
   fbase 0x01d3e3b3 7 (.or 7 29),
   fbase 0x0068e8b3 17 (.or 17 6),
   fbase 0x0205c303 6 (.byte true 32),
   fbase 0x0215ce83 29 (.byte true 33),
   fbase 0x0225c403 8 (.byte true 34),
   fbase 0x02358483 9 (.byte false 35),
   fbase 0x0fffff93 31 (.andi 31 255),
   fshort 0x0e420f22 (.C_SLLI (8, .Regidx 30)) 30 (.slli 30 8),
   fshort 0x02e20e42 (.C_SLLI (16, .Regidx 28)) 28 (.slli 28 16),
   fshort 0x6f3302e2 (.C_SLLI (24, .Regidx 5)) 5 (.slli 5 24),
   fbase 0x01ff6f33 30 (.or 30 31),
   fbase 0x01c2e2b3 5 (.or 5 28),
   fbase 0x0ff4fe13 28 (.andi 9 255),
   fshort 0x6e330422 (.C_SLLI (8, .Regidx 8)) 8 (.slli 8 8),
   fbase 0x01c46e33 28 (.or 8 28),
   fbase 0x02061f93 31 (.slli 12 32),
   fshort 0x03620ec2 (.C_SLLI (16, .Regidx 29)) 29 (.slli 29 16),
   fshort 0xdf930362 (.C_SLLI (24, .Regidx 6)) 6 (.slli 6 24),
   fbase 0x020fdf93 31 (.srli 31 32),
   fbase 0x01d36333 6 (.or 6 29),
   fbase 0x01e2e2b3 5 (.or 5 30),
   fbase 0x01c36333 6 (.or 6 28)]

def storeRows : Switch.Code :=
  [(0xffffffff80272c64, short 0xcd58cd14 (.C_SW (6, .Cregidx 2, .Cregidx 5))
     (.explicit (.STORE (24, .Regidx 13, .Regidx 10, 4)))),
   (0xffffffff80272c66, short 0xd11ccd58 (.C_SW (7, .Cregidx 2, .Cregidx 6))
     (.explicit (.STORE (28, .Regidx 14, .Regidx 10, 4)))),
   (0xffffffff80272c68, short 0x2223d11c (.C_SW (8, .Cregidx 2, .Cregidx 7))
     (.explicit (.STORE (32, .Regidx 15, .Regidx 10, 4)))),
   (0xffffffff80272c6a, base 0x03052223 (.explicit (.STORE (36, .Regidx 16, .Regidx 10, 4)))),
   (0xffffffff80272c6e, base 0xd00e06b7 (.lui 13 0xd00e0)),
   (0xffffffff80272c72, base 0x02752423 (.explicit (.STORE (40, .Regidx 7, .Regidx 10, 4)))),
   (0xffffffff80272c76, base 0x03152623 (.explicit (.STORE (44, .Regidx 17, .Regidx 10, 4)))),
   (0xffffffff80272c7a, base 0x02652823 (.explicit (.STORE (48, .Regidx 6, .Regidx 10, 4)))),
   (0xffffffff80272c7e, base 0x02552a23 (.explicit (.STORE (52, .Regidx 5, .Regidx 10, 4)))),
   (0xffffffff80272c82, base 0xeed68693 (.addi 13 13 3821)),
   (0xffffffff80272c86, short 0x3423e10c (.C_SD (0, .Cregidx 2, .Cregidx 3))
     (.explicit (.STORE (0, .Regidx 11, .Regidx 10, 8)))),
   (0xffffffff80272c88, base 0x01f53423 (.explicit (.STORE (8, .Regidx 31, .Regidx 10, 8)))),
   (0xffffffff80272c8c, short 0xc950c914 (.C_SW (4, .Cregidx 2, .Cregidx 5))
     (.explicit (.STORE (16, .Regidx 13, .Regidx 10, 4)))),
   (0xffffffff80272c8e, short 0x6422c950 (.C_SW (5, .Cregidx 2, .Cregidx 4))
     (.explicit (.STORE (20, .Regidx 12, .Regidx 10, 4))))]

def restoreRows : Switch.Code :=
  [(0xffffffff80272c90, short 0x64826422 (.C_LDSP (1, .Regidx 8))
     (.explicit (.LOAD (8, .Regidx 2, .Regidx 8, false, 8)))),
   (0xffffffff80272c92, short 0x01416482 (.C_LDSP (0, .Regidx 9))
     (.explicit (.LOAD (0, .Regidx 2, .Regidx 9, false, 8)))),
   (0xffffffff80272c94, short 0x80820141 (.C_ADDI (16, .Regidx 2)) (.addi 2 2 16)),
   (0xffffffff80272c96, short 0x45898082 (.C_JR (.Regidx 1))
     (.explicit (.JALR (0, .Regidx 1, .Regidx 0))))]

def parseRows : Switch.Code :=
  nonnullRows ++ code 0xffffffff80272aa6 sizeMoves ++ boundRows ++
    code 0xffffffff80272afc magicMoves ++ magicRows

def bodyRows : Switch.Code :=
  saveRows ++ code 0xffffffff80272b30 bodyMoves ++ storeRows ++ restoreRows

def rows : Switch.Code := parseRows ++ bodyRows

theorem row_count : rows.length = 152 := by decide +kernel

end M0.Rust.Fdt
