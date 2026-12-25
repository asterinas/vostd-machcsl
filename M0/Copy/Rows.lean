import M0.MappedLoop
import M0.EarlyBase
import MachCSL.WpSmodeTail
import MachCSL.WpMappedMem64

/-! The ELF's memcpy thunk and the aligned, whole-doubleword path of
compiler_builtins::mem::memcpy. This is the large-copy path used when
publishing EarlyBootInfo. -/

namespace M0.Copy
open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def entry : Addr := 0xffffffff80278a9e
def loopPC : Addr := 0xffffffff802785d0
def exitPC : Addr := 0xffffffff802785e0

def beginRows : Switch.Code :=
  [(entry, base 0x00000317 (.auipc 6 0)),
   (0xffffffff80278aa2, base 0xaa230067 (.explicit (.JALR (0xaa2, .Regidx 6, .Regidx 0)))),
   (0xffffffff80278540, short 0x46c11141 (.C_ADDI (48, .Regidx 2)) (.addi 2 2 0xff0)),
   (0xffffffff80278542, short 0x6d6346c1 (.C_LI (16, .Regidx 13)) (.addi 13 0 16)),
   (0xffffffff80278544, base 0x06d66d63 (.branch .BLTU 12 13 0x7a)),
   (0xffffffff80278548, base 0x40a006b3 (.sub 13 0 10)),
   (0xffffffff8027854c, short 0x07338a9d (.C_ANDI (7, .Cregidx 5))
     (.explicit (.ITYPE (7, .Regidx 13, .Regidx 13, .ANDI)))),
   (0xffffffff8027854e, base 0x00d50733 (.add 14 10 13)),
   (0xffffffff80278552, base 0x00e57d63 (.branch .BGEU 10 14 0x1a))]

def alignRows : Switch.Code :=
  [(0xffffffff8027856c, short 0x8e1595b6 (.C_ADD (.Regidx 11, .Regidx 13)) (.add 11 11 13)),
   (0xffffffff8027856e, short 0x77938e15 (.C_SUB (.Cregidx 4, .Cregidx 5)) (.sub 12 12 13)),
   (0xffffffff80278570, base 0xff867793 (.explicit (.ITYPE (0xff8, .Regidx 12, .Regidx 15, .ANDI)))),
   (0xffffffff80278574, base 0x0075f813 (.explicit (.ITYPE (7, .Regidx 11, .Regidx 16, .ANDI)))),
   (0xffffffff80278578, base 0x00f706b3 (.add 13 14 15)),
   (0xffffffff8027857c, base 0x04080763 (.branch .BEQ 16 0 0x4e)),
   (0xffffffff802785ca, base 0x0cd77b63 (.branch .BGEU 14 13 0xd6)),
   (0xffffffff802785ce, short 0x3883882e (.C_MV (.Regidx 16, .Regidx 11)) (.add 16 0 11))]

def loadRows : Switch.Code :=
  [(loopPC, base 0x00083883 (.explicit (.LOAD (0, .Regidx 16, .Regidx 17, false, 8))))]

def storeRows : Switch.Code :=
  [(0xffffffff802785d4, base 0x01173023 (.sd 14 17))]

def advanceRows : Switch.Code :=
  [(0xffffffff802785d8, short 0x08210721 (.C_ADDI (8, .Regidx 14)) (.addi 14 14 8)),
   (0xffffffff802785da, short 0x6ae30821 (.C_ADDI (8, .Regidx 16)) (.addi 16 16 8)),
   (0xffffffff802785dc, base 0xfed76ae3 (.branch .BLTU 14 13 0x1ff4))]

def loopRows := loadRows ++ storeRows ++ advanceRows

def exitRows : Switch.Code :=
  [(exitPC, short 0xc883a0c1 (.C_J 0x60) (.explicit (.JAL (0xc0, .Regidx 0)))),
   (0xffffffff802786a0, short 0x8a1d95be (.C_ADD (.Regidx 11, .Regidx 15)) (.add 11 11 15)),
   (0xffffffff802786a2, short 0x87338a1d (.C_ANDI (7, .Cregidx 4))
     (.explicit (.ITYPE (7, .Regidx 12, .Regidx 12, .ANDI)))),
   (0xffffffff802786a4, base 0x00c68733 (.add 14 13 12)),
   (0xffffffff802786a8, base 0x00e6fa63 (.branch .BGEU 13 14 0x14)),
   (0xffffffff802786bc, short 0x80820141 (.C_ADDI (16, .Regidx 2)) (.addi 2 2 16)),
   (0xffffffff802786be, short 0x28038082 (.C_JR (.Regidx 1))
     (.explicit (.JALR (0, .Regidx 1, .Regidx 0))))]

def rows := beginRows ++ alignRows ++ loopRows ++ exitRows

theorem row_count : rows.length = 29 := by decide +kernel

end M0.Copy
