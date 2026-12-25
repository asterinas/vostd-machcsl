import M0.Copy
import M0.EarlyCheck
import M0.PostFdtCopy

/-! Final field stores, publication and return from the two nested
EarlyBootInfo initializers. The successful parse path returns to the
first instruction below. -/

namespace M0.Publish
open MachCSL LeanRV64D M0.Bare M0.Early

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def start : Addr := 0xffffffff80258cd4
def popPC : Addr := 0xffffffff80258d16
def caller : Addr := 0xffffffff80260760
def outerPA : Addr := 0x80244f70
def stack : Addr := 0xffffffff80241e70
def flag : Addr := 0xffffffff8028f5b0

def prepare : List Site :=
  [baseAt 0xffffffff80258cd4 0x00023517 (.core (.simple (.auipc 10 35))),
   shortAt 0xffffffff80258cd8 0x0513459d (.C_LI (7, .Regidx 11)) (.core (.simple (.addi 11 0 7))),
   baseAt 0xffffffff80258cda 0x1cc50513 (.core (.simple (.addi 10 10 460))),
   baseAt 0xffffffff80258cde 0x04a93023 (.store .sd 18 10 64),
   baseAt 0xffffffff80258ce2 0x04b93423 (.store .sd 18 11 72),
   baseAt 0xffffffff80258ce6 0x05593823 (.store .sd 18 21 80),
   baseAt 0xffffffff80258cea 0x05493c23 (.store .sd 18 20 88),
   baseAt 0xffffffff80258cee 0x07693023 (.store .sd 18 22 96),
   baseAt 0xffffffff80258cf2 0x07793423 (.store .sd 18 23 104),
   shortAt 0xffffffff80258cf6 0xfc02e802 (.C_SDSP (2, .Regidx 0)) (.store .sd 2 0 16),
   shortAt 0xffffffff80258cf8 0x660dfc02 (.C_SDSP (7, .Regidx 0)) (.store .sd 2 0 56),
   shortAt 0xffffffff80258cfa 0x0613660d (.C_LUI (3, .Regidx 12)) (.core (.simple (.lui 12 3))),
   baseAt 0xffffffff80258cfc 0x07060613 (.core (.simple (.addi 12 12 112))),
   shortAt 0xffffffff80258d00 0x8522080c (.C_ADDI4SPN (.Cregidx 3, 4)) (.core (.simple (.addi 11 2 16))),
   shortAt 0xffffffff80258d02 0x00978522 (.C_MV (.Regidx 10, .Regidx 8)) (.core (.simple (.add 10 0 8))),
   baseAt 0xffffffff80258d04 0x00020097 (.core (.simple (.auipc 1 32))),
   baseAt 0xffffffff80258d08 0xd9a080e7 (.core (.jalr 1 1 3482))]

def release : List Site :=
  [shortAt 0xffffffff80258d0c 0x000f4509 (.C_LI (2, .Regidx 10)) (.core (.simple (.addi 10 0 2))),
   baseAt 0xffffffff80258d0e 0x0310000f (.core (.fence 0 3 1 0 0)),
   baseAt 0xffffffff80258d12 0x00a48023 (.store .sb 9 10 0)]

def pop : Switch.Code :=
  [(0xffffffff80258d16, short 0x658d8522 (.C_MV (.Regidx 10, .Regidx 8)) (.add 10 0 8)),
   (0xffffffff80258d18, short 0x8593658d (.C_LUI (3, .Regidx 11)) (.lui 11 3)),
   (0xffffffff80258d1a, base 0xf1058593 (.addi 11 11 3856)),
   (0xffffffff80258d1e, short 0x70be912e (.C_ADD (.Regidx 2, .Regidx 11)) (.add 2 2 11)),
   (0xffffffff80258d20, short 0x741e70be (.C_LDSP (61, .Regidx 1)) (.explicit (.LOAD (488, .Regidx 2, .Regidx 1, false, 8)))),
   (0xffffffff80258d22, short 0x64fe741e (.C_LDSP (60, .Regidx 8)) (.explicit (.LOAD (480, .Regidx 2, .Regidx 8, false, 8)))),
   (0xffffffff80258d24, short 0x695e64fe (.C_LDSP (59, .Regidx 9)) (.explicit (.LOAD (472, .Regidx 2, .Regidx 9, false, 8)))),
   (0xffffffff80258d26, short 0x69be695e (.C_LDSP (58, .Regidx 18)) (.explicit (.LOAD (464, .Regidx 2, .Regidx 18, false, 8)))),
   (0xffffffff80258d28, short 0x6a1e69be (.C_LDSP (57, .Regidx 19)) (.explicit (.LOAD (456, .Regidx 2, .Regidx 19, false, 8)))),
   (0xffffffff80258d2a, short 0x7afa6a1e (.C_LDSP (56, .Regidx 20)) (.explicit (.LOAD (448, .Regidx 2, .Regidx 20, false, 8)))),
   (0xffffffff80258d2c, short 0x7b5a7afa (.C_LDSP (55, .Regidx 21)) (.explicit (.LOAD (440, .Regidx 2, .Regidx 21, false, 8)))),
   (0xffffffff80258d2e, short 0x7bba7b5a (.C_LDSP (54, .Regidx 22)) (.explicit (.LOAD (432, .Regidx 2, .Regidx 22, false, 8)))),
   (0xffffffff80258d30, short 0x617d7bba (.C_LDSP (53, .Regidx 23)) (.explicit (.LOAD (424, .Regidx 2, .Regidx 23, false, 8)))),
   (0xffffffff80258d32, short 0x8082617d (.C_ADDI16SP 31) (.addi 2 2 496)),
   (0xffffffff80258d34, short 0x55178082 (.C_JR (.Regidx 1)) (.explicit (.JALR (0, .Regidx 1, .Regidx 0)))),
   (0xffffffff80258b82, short 0x60a28522 (.C_MV (.Regidx 10, .Regidx 8)) (.add 10 0 8)),
   (0xffffffff80258b84, short 0x640260a2 (.C_LDSP (1, .Regidx 1)) (.explicit (.LOAD (8, .Regidx 2, .Regidx 1, false, 8)))),
   (0xffffffff80258b86, short 0x01416402 (.C_LDSP (0, .Regidx 8)) (.explicit (.LOAD (0, .Regidx 2, .Regidx 8, false, 8)))),
   (0xffffffff80258b88, short 0x80820141 (.C_ADDI (16, .Regidx 2)) (.addi 2 2 16)),
   (0xffffffff80258b8a, short 0x71418082 (.C_JR (.Regidx 1)) (.explicit (.JALR (0, .Regidx 1, .Regidx 0))))]

def rows := code prepare ++ Copy.rows ++ code release ++ pop

theorem count : rows.length = 69 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Publish
