import M0.PostFdtBase

/-! Success path after the first FDT header check, including the two
uncontended Once initializations. Both retry branches have their actual
backwards displacement. The last row targets the early boot builder. -/

namespace M0.Rust.PostFdt

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def copyRows : Switch.Code :=
  [(0xffffffff8026071c, short 0xc5296506 (.C_LDSP (8, .Regidx 10))
     (.explicit (.LOAD (64, .Regidx 2, .Regidx 10, false, 8)))),
   (0xffffffff8026071e, short 0x7506c529 (.C_BEQZ (37, .Cregidx 2)) (.branch .BEQ 10 0 74)),
   (0xffffffff80260720, short 0x75a67506 (.C_LDSP (12, .Regidx 10))
     (.explicit (.LOAD (96, .Regidx 2, .Regidx 10, false, 8)))),
   (0xffffffff80260722, short 0x764675a6 (.C_LDSP (13, .Regidx 11))
     (.explicit (.LOAD (104, .Regidx 2, .Regidx 11, false, 8)))),
   (0xffffffff80260724, short 0x66867646 (.C_LDSP (14, .Regidx 12))
     (.explicit (.LOAD (112, .Regidx 2, .Regidx 12, false, 8)))),
   (0xffffffff80260726, short 0x67266686 (.C_LDSP (8, .Regidx 13))
     (.explicit (.LOAD (64, .Regidx 2, .Regidx 13, false, 8)))),
   (0xffffffff80260728, short 0x67c66726 (.C_LDSP (9, .Regidx 14))
     (.explicit (.LOAD (72, .Regidx 2, .Regidx 14, false, 8)))),
   (0xffffffff8026072a, short 0x686667c6 (.C_LDSP (10, .Regidx 15))
     (.explicit (.LOAD (80, .Regidx 2, .Regidx 15, false, 8)))),
   (0xffffffff8026072c, short 0xf42a6866 (.C_LDSP (11, .Regidx 16))
     (.explicit (.LOAD (88, .Regidx 2, .Regidx 16, false, 8)))),
   (0xffffffff8026072e, short 0xf82ef42a (.C_SDSP (5, .Regidx 10))
     (.explicit (.STORE (40, .Regidx 10, .Regidx 2, 8)))),
   (0xffffffff80260730, short 0xfc32f82e (.C_SDSP (6, .Regidx 11))
     (.explicit (.STORE (48, .Regidx 11, .Regidx 2, 8)))),
   (0xffffffff80260732, short 0xe436fc32 (.C_SDSP (7, .Regidx 12))
     (.explicit (.STORE (56, .Regidx 12, .Regidx 2, 8)))),
   (0xffffffff80260734, short 0xe83ae436 (.C_SDSP (1, .Regidx 13))
     (.explicit (.STORE (8, .Regidx 13, .Regidx 2, 8)))),
   (0xffffffff80260736, short 0xec3ee83a (.C_SDSP (2, .Regidx 14))
     (.explicit (.STORE (16, .Regidx 14, .Regidx 2, 8)))),
   (0xffffffff80260738, short 0xf042ec3e (.C_SDSP (3, .Regidx 15))
     (.explicit (.STORE (24, .Regidx 15, .Regidx 2, 8)))),
   (0xffffffff8026073a, short 0xc517f042 (.C_SDSP (4, .Regidx 16))
     (.explicit (.STORE (32, .Regidx 16, .Regidx 2, 8)))),
   (0xffffffff8026073c, base 0x0002c517 (.auipc 10 0x2c)),
   (0xffffffff80260740, base 0xab450513 (.addi 10 10 2740)),
   (0xffffffff80260744, short 0x8097002c (.C_ADDI4SPN (.Cregidx 3, 2)) (.addi 11 2 8)),
   (0xffffffff80260746, base 0xffff8097 (.auipc 1 0xffff8)),
   (0xffffffff8026074a, base 0x24e080e7 (.explicit (.JALR (590, .Regidx 1, .Regidx 1))))]

def fastRows : Switch.Code :=
  [(0xffffffff80258994, base 0x03850603 (.explicit (.LOAD (56, .Regidx 10, .Regidx 12, false, 1)))),
   (0xffffffff80258998, short 0x000f4689 (.C_LI (2, .Regidx 13)) (.addi 13 0 2)),
   (0xffffffff8025899a, base 0x0230000f (.explicit (.FENCE (0, 2, 3, .Regidx 0, .Regidx 0)))),
   (0xffffffff8025899e, base 0x00d61363 (.branch .BNE 12 13 6))]

def enterRows : Switch.Code :=
  [(0xffffffff802589a4, short 0xe4061141 (.C_ADDI (48, .Regidx 2)) (.addi 2 2 4080)),
   (0xffffffff802589a6, short 0xe022e406 (.C_SDSP (1, .Regidx 1))
     (.explicit (.STORE (8, .Regidx 1, .Regidx 2, 8)))),
   (0xffffffff802589a8, short 0x842ae022 (.C_SDSP (0, .Regidx 8))
     (.explicit (.STORE (0, .Regidx 8, .Regidx 2, 8)))),
   (0xffffffff802589aa, short 0x0097842a (.C_MV (.Regidx 8, .Regidx 10)) (.add 8 0 10)),
   (0xffffffff802589ac, base 0x00000097 (.auipc 1 0x0)),
   (0xffffffff802589b0, base 0x012080e7 (.explicit (.JALR (18, .Regidx 1, .Regidx 1))))]

def startRows : Switch.Code :=
  [(0xffffffff802589be, short 0xe4061141 (.C_ADDI (48, .Regidx 2)) (.addi 2 2 4080)),
   (0xffffffff802589c0, short 0x0613e406 (.C_SDSP (1, .Regidx 1))
     (.explicit (.STORE (8, .Regidx 1, .Regidx 2, 8)))),
   (0xffffffff802589c2, base 0x0ff00613 (.addi 12 0 255)),
   (0xffffffff802589c6, base 0x03850693 (.addi 13 10 56)),
   (0xffffffff802589ca, short 0xa7af4705 (.C_LI (1, .Regidx 14)) (.addi 14 0 1))]

def exchangeRows : Switch.Code :=
  [(0xffffffff802589cc, base 0x1406a7af (.explicit (.LOADRES (true, false, .Regidx 13, 4, .Regidx 15)))),
   (0xffffffff802589d0, base 0x00c7f833 (.and 16 15 12)),
   (0xffffffff802589d4, base 0x00081c63 (.branch .BNE 16 0 24)),
   (0xffffffff802589d8, base 0x00e7c833 (.explicit (.RTYPE (.Regidx 14, .Regidx 15, .Regidx 16, .XOR)))),
   (0xffffffff802589dc, base 0x00c87833 (.and 16 16 12)),
   (0xffffffff802589e0, base 0x0107c833 (.explicit (.RTYPE (.Regidx 16, .Regidx 15, .Regidx 16, .XOR)))),
   (0xffffffff802589e4, base 0x1906a82f
     (.explicit (.STORECON (false, false, .Regidx 16, .Regidx 13, 4, .Regidx 16)))),
   (0xffffffff802589e8, base 0xfe0812e3 (.branch .BNE 16 0 8164))]

def testRows : Switch.Code :=
  [(0xffffffff802589ec, base 0x0ff7f813 (.explicit (.ITYPE (255, .Regidx 15, .Regidx 16, .ANDI)))),
   (0xffffffff802589f0, base 0x02080c63 (.branch .BEQ 16 0 56))]

def publishRows : Switch.Code :=
  [(0xffffffff80258a28, short 0x75947190 (.C_LD (4, .Cregidx 3, .Cregidx 4))
     (.explicit (.LOAD (32, .Regidx 11, .Regidx 12, false, 8)))),
   (0xffffffff80258a2a, short 0x79987594 (.C_LD (5, .Cregidx 3, .Cregidx 5))
     (.explicit (.LOAD (40, .Regidx 11, .Regidx 13, false, 8)))),
   (0xffffffff80258a2c, short 0x619c7998 (.C_LD (6, .Cregidx 3, .Cregidx 6))
     (.explicit (.LOAD (48, .Regidx 11, .Regidx 14, false, 8)))),
   (0xffffffff80258a2e, short 0xb803619c (.C_LD (0, .Cregidx 3, .Cregidx 7))
     (.explicit (.LOAD (0, .Regidx 11, .Regidx 15, false, 8)))),
   (0xffffffff80258a30, base 0x0085b803 (.explicit (.LOAD (8, .Regidx 11, .Regidx 16, false, 8)))),
   (0xffffffff80258a34, base 0x0105b883 (.explicit (.LOAD (16, .Regidx 11, .Regidx 17, false, 8)))),
   (0xffffffff80258a38, short 0xf1106d8c (.C_LD (3, .Cregidx 3, .Cregidx 3))
     (.explicit (.LOAD (24, .Regidx 11, .Regidx 11, false, 8)))),
   (0xffffffff80258a3a, short 0xf514f110 (.C_SD (4, .Cregidx 2, .Cregidx 4))
     (.explicit (.STORE (32, .Regidx 12, .Regidx 10, 8)))),
   (0xffffffff80258a3c, short 0xf918f514 (.C_SD (5, .Cregidx 2, .Cregidx 5))
     (.explicit (.STORE (40, .Regidx 13, .Regidx 10, 8)))),
   (0xffffffff80258a3e, short 0xe11cf918 (.C_SD (6, .Cregidx 2, .Cregidx 6))
     (.explicit (.STORE (48, .Regidx 14, .Regidx 10, 8)))),
   (0xffffffff80258a40, short 0x3423e11c (.C_SD (0, .Cregidx 2, .Cregidx 7))
     (.explicit (.STORE (0, .Regidx 15, .Regidx 10, 8)))),
   (0xffffffff80258a42, base 0x01053423 (.explicit (.STORE (8, .Regidx 16, .Regidx 10, 8)))),
   (0xffffffff80258a46, base 0x01153823 (.explicit (.STORE (16, .Regidx 17, .Regidx 10, 8)))),
   (0xffffffff80258a4a, short 0x4589ed0c (.C_SD (3, .Cregidx 2, .Cregidx 3))
     (.explicit (.STORE (24, .Regidx 11, .Regidx 10, 8))))]

def releaseRows : Switch.Code :=
  [(0xffffffff80258a4c, short 0x000f4589 (.C_LI (2, .Regidx 11)) (.addi 11 0 2)),
   (0xffffffff80258a4e, base 0x0310000f (.explicit (.FENCE (0, 3, 1, .Regidx 0, .Regidx 0)))),
   (0xffffffff80258a52, base 0x02b50c23 (.explicit (.STORE (56, .Regidx 11, .Regidx 10, 1))))]

def leaveRows : Switch.Code :=
  [(0xffffffff80258a56, short 0x014160a2 (.C_LDSP (1, .Regidx 1))
     (.explicit (.LOAD (8, .Regidx 2, .Regidx 1, false, 8)))),
   (0xffffffff80258a58, short 0x80820141 (.C_ADDI (16, .Regidx 2)) (.addi 2 2 16)),
   (0xffffffff80258a5a, short 0x45898082 (.C_JR (.Regidx 1))
     (.explicit (.JALR (0, .Regidx 1, .Regidx 0))))]

def returnRows : Switch.Code :=
  [(0xffffffff802589b4, short 0x60a28522 (.C_MV (.Regidx 10, .Regidx 8)) (.add 10 0 8)),
   (0xffffffff802589b6, short 0x640260a2 (.C_LDSP (1, .Regidx 1))
     (.explicit (.LOAD (8, .Regidx 2, .Regidx 1, false, 8)))),
   (0xffffffff802589b8, short 0x01416402 (.C_LDSP (0, .Regidx 8))
     (.explicit (.LOAD (0, .Regidx 2, .Regidx 8, false, 8)))),
   (0xffffffff802589ba, short 0x80820141 (.C_ADDI (16, .Regidx 2)) (.addi 2 2 16)),
   (0xffffffff802589bc, short 0x11418082 (.C_JR (.Regidx 1))
     (.explicit (.JALR (0, .Regidx 1, .Regidx 0))))]

def earlyRows : Switch.Code :=
  [(0xffffffff8026074e, base 0x0002c517 (.auipc 10 0x2c)),
   (0xffffffff80260752, base 0xdf250513 (.addi 10 10 3570)),
   (0xffffffff80260756, short 0x8097858a (.C_MV (.Regidx 11, .Regidx 2)) (.add 11 0 2)),
   (0xffffffff80260758, base 0xffff8097 (.auipc 1 0xffff8)),
   (0xffffffff8026075c, base 0x404080e7 (.explicit (.JALR (1028, .Regidx 1, .Regidx 1))))]

def fast2Rows : Switch.Code :=
  [(0xffffffff80258b5c, short 0x962a660d (.C_LUI (3, .Regidx 12)) (.lui 12 0x3)),
   (0xffffffff80258b5e, short 0x0603962a (.C_ADD (.Regidx 12, .Regidx 10)) (.add 12 12 10)),
   (0xffffffff80258b60, base 0x07060603 (.explicit (.LOAD (112, .Regidx 12, .Regidx 12, false, 1)))),
   (0xffffffff80258b64, short 0x000f4689 (.C_LI (2, .Regidx 13)) (.addi 13 0 2)),
   (0xffffffff80258b66, base 0x0230000f (.explicit (.FENCE (0, 2, 3, .Regidx 0, .Regidx 0)))),
   (0xffffffff80258b6a, base 0x00d61363 (.branch .BNE 12 13 6))]

def enter2Rows : Switch.Code :=
  [(0xffffffff80258b70, short 0xe4061141 (.C_ADDI (48, .Regidx 2)) (.addi 2 2 4080)),
   (0xffffffff80258b72, short 0xe022e406 (.C_SDSP (1, .Regidx 1))
     (.explicit (.STORE (8, .Regidx 1, .Regidx 2, 8)))),
   (0xffffffff80258b74, short 0x618ce022 (.C_SDSP (0, .Regidx 8))
     (.explicit (.STORE (0, .Regidx 8, .Regidx 2, 8)))),
   (0xffffffff80258b76, short 0x842a618c (.C_LD (0, .Cregidx 3, .Cregidx 3))
     (.explicit (.LOAD (0, .Regidx 11, .Regidx 11, false, 8)))),
   (0xffffffff80258b78, short 0x0097842a (.C_MV (.Regidx 8, .Regidx 10)) (.add 8 0 10)),
   (0xffffffff80258b7a, base 0x00000097 (.auipc 1 0x0)),
   (0xffffffff80258b7e, base 0x012080e7 (.explicit (.JALR (18, .Regidx 1, .Regidx 1))))]

def start2Rows : Switch.Code :=
  [(0xffffffff80258b8c, short 0xf7867141 (.C_ADDI16SP 33) (.addi 2 2 3600)),
   (0xffffffff80258b8e, short 0xf3a2f786 (.C_SDSP (61, .Regidx 1))
     (.explicit (.STORE (488, .Regidx 1, .Regidx 2, 8)))),
   (0xffffffff80258b90, short 0xefa6f3a2 (.C_SDSP (60, .Regidx 8))
     (.explicit (.STORE (480, .Regidx 8, .Regidx 2, 8)))),
   (0xffffffff80258b92, short 0xebcaefa6 (.C_SDSP (59, .Regidx 9))
     (.explicit (.STORE (472, .Regidx 9, .Regidx 2, 8)))),
   (0xffffffff80258b94, short 0xe7ceebca (.C_SDSP (58, .Regidx 18))
     (.explicit (.STORE (464, .Regidx 18, .Regidx 2, 8)))),
   (0xffffffff80258b96, short 0xe3d2e7ce (.C_SDSP (57, .Regidx 19))
     (.explicit (.STORE (456, .Regidx 19, .Regidx 2, 8)))),
   (0xffffffff80258b98, short 0xff56e3d2 (.C_SDSP (56, .Regidx 20))
     (.explicit (.STORE (448, .Regidx 20, .Regidx 2, 8)))),
   (0xffffffff80258b9a, short 0xfb5aff56 (.C_SDSP (55, .Regidx 21))
     (.explicit (.STORE (440, .Regidx 21, .Regidx 2, 8)))),
   (0xffffffff80258b9c, short 0xf75efb5a (.C_SDSP (54, .Regidx 22))
     (.explicit (.STORE (432, .Regidx 22, .Regidx 2, 8)))),
   (0xffffffff80258b9e, short 0x660df75e (.C_SDSP (53, .Regidx 23))
     (.explicit (.STORE (424, .Regidx 23, .Regidx 2, 8)))),
   (0xffffffff80258ba0, short 0x0613660d (.C_LUI (3, .Regidx 12)) (.lui 12 0x3)),
   (0xffffffff80258ba2, base 0xf1060613 (.addi 12 12 3856)),
   (0xffffffff80258ba6, base 0x40c10133 (.sub 2 2 12)),
   (0xffffffff80258baa, short 0x690d842a (.C_MV (.Regidx 8, .Regidx 10)) (.add 8 0 10)),
   (0xffffffff80258bac, short 0x0493690d (.C_LUI (3, .Regidx 18)) (.lui 18 0x3)),
   (0xffffffff80258bae, base 0x07090493 (.addi 9 18 112)),
   (0xffffffff80258bb2, short 0x051394aa (.C_ADD (.Regidx 9, .Regidx 10)) (.add 9 9 10)),
   (0xffffffff80258bb4, base 0x0ff00513 (.addi 10 0 255)),
   (0xffffffff80258bb8, short 0xa6af4605 (.C_LI (1, .Regidx 12)) (.addi 12 0 1))]

def exchange2Rows : Switch.Code :=
  [(0xffffffff80258bba, base 0x1404a6af (.explicit (.LOADRES (true, false, .Regidx 9, 4, .Regidx 13)))),
   (0xffffffff80258bbe, base 0x00a6f733 (.and 14 13 10)),
   (0xffffffff80258bc2, short 0xc733eb01 (.C_BNEZ (8, .Cregidx 6)) (.branch .BNE 14 0 16)),
   (0xffffffff80258bc4, base 0x00c6c733 (.explicit (.RTYPE (.Regidx 12, .Regidx 13, .Regidx 14, .XOR)))),
   (0xffffffff80258bc8, short 0x8f358f69 (.C_AND (.Cregidx 6, .Cregidx 2)) (.and 14 14 10)),
   (0xffffffff80258bca, short 0xa72f8f35 (.C_XOR (.Cregidx 6, .Cregidx 5))
     (.explicit (.RTYPE (.Regidx 13, .Regidx 14, .Regidx 14, .XOR)))),
   (0xffffffff80258bcc, base 0x18e4a72f
     (.explicit (.STORECON (false, false, .Regidx 14, .Regidx 9, 4, .Regidx 14)))),
   (0xffffffff80258bd0, short 0xf713f76d (.C_BNEZ (245, .Cregidx 6)) (.branch .BNE 14 0 8170))]

def test2Rows : Switch.Code :=
  [(0xffffffff80258bd2, base 0x0ff6f713 (.explicit (.ITYPE (255, .Regidx 13, .Regidx 14, .ANDI)))),
   (0xffffffff80258bd6, short 0xf693c731 (.C_BEQZ (38, .Cregidx 6)) (.branch .BEQ 14 0 76))]


def rows : Switch.Code :=
  copyRows ++ fastRows ++ enterRows ++ startRows ++
  exchangeRows ++ testRows ++ publishRows ++ releaseRows ++
  leaveRows ++ returnRows ++ earlyRows ++ fast2Rows ++
  enter2Rows ++ start2Rows ++ exchange2Rows ++ test2Rows

end M0.Rust.PostFdt
