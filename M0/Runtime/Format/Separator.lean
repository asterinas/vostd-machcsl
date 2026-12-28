import M0.Runtime.Format.Slice

/-! Follow the formatter's short-literal branch after the level. The two
bytes are selected by the length in the format string and use the same
writer as the level, with a different return address. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

def literalPC := KA.fmtWrite + 0x80
def literalSites : List Site := rv_sites% snapshot [returnPC,literalPC]
def literalPath := literalSites ++ writer

structure Separator (img : Image) : Prop where
  size : Literal img (formatString+1) 1 2
  colon : Literal img (formatString+2) 1 0x3a
  space : Literal img (formatString+3) 1 0x20

def afterLevel (r : RegMap) (v : PAddr) := sent (request r) (infoText+4) v

def short (r : RegMap) (v : PAddr) :=
  let s := (((afterLevel r v).set 23 1).set 20 2).set 12 (formatString+1)
  let s := ((s.set 10 0x0200000000000000).set 19 (formatString+2)).set 10 (KA.serialPort+2)
  ((s.set 11 (formatString+2)).set 12 2).set 1 literalPC

def colonRequest (r : RegMap) (v : PAddr) :=
  let s := (((short r v).set 13 (formatString+2)).set 10 0x44424000).set 12 (formatString+4)
  ((s.set 17 0x4442434e).set 16 2).set 10 0x3a

variable {img : Image} {st : Bytes} {rest : Memory}

theorem shortRun (r : RegMap) (v : PAddr) (data : Separator img)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run returnPC (frame (afterLevel r v) st rest) literalSites Allocation.imageBank =
      some (writerPC,frame (short r v) st rest) := by
  have enter : Early.run returnPC (frame (afterLevel r v) st rest) literalSites Allocation.imageBank =
      Early.run (KA.fmtWrite+0x62) (frame ((afterLevel r v).set 23 1) st rest)
        (literalSites.drop 2) Allocation.imageBank := by kernel_rfl
  rw [enter]
  dsimp only [literalSites,List.drop]
  rw [load .lbu 20 19 0 (formatString+1) (KA.fmtWrite+0x66) (data.size.word ro)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem colonRun (r : RegMap) (v : PAddr) (data : Separator img)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run returnPC (frame (afterLevel r v) st rest) literalPath Allocation.imageBank =
      some (requestPC,frame (colonRequest r v) st rest) := by
  apply chain (shortRun r v data ro)
  have enter : Early.run writerPC (frame (short r v) st rest) writer Allocation.imageBank =
      Early.run (writerPC+0x10) (frame ((((((short r v).set 13 (formatString+2)).set 10 0x44424000).set 12
          (formatString+4)).set 17 0x4442434e).set 16 2) st rest)
        (writer.drop 6) Allocation.imageBank := by kernel_rfl
  rw [enter]
  dsimp only [writer,List.drop]
  rw [load .lbu 10 13 0 (formatString+2) requestPC (data.colon.word ro)]
  rfl

theorem colonLive (r : RegMap) (v : PAddr) :
    Live literalPC (colonRequest r v) (formatString+2) (formatString+4) 0x3a := by
  constructor <;> kernel_rfl

theorem space {m : Memory} (h : Separator img) (ro : ReadOnly img m) :
    readable Allocation.imageBank m (formatString+4) (formatString+2+1) [0x20] :=
  ⟨by decide +kernel,by decide +kernel,h.space.word ro,by rfl⟩

end M0.Runtime.Format.Console
