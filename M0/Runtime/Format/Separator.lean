import M0.Runtime.Format.Slice

/-! Follow the formatter's short-literal branch after the level. The two
bytes are selected by the length in the format string and use the same
writer as the level, with a different return address. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

def literalPC := rv_pc% KA.fmtWrite [47]
def literalSites : List Site := rv_sites% KA.formatSnapshot [returnPC,literalPC]
def literalPath := literalSites ++ writer

structure Separator (img : Image) : Prop where
  size : Literal img (formatString+1) 1 2
  colon : Literal img (formatString+2) 1 0x3a
  space : Literal img (formatString+3) 1 0x20

def afterLevel (r : RegMap) (v : PAddr) (d : LogFrame := .metadata) := sent (request r d) (infoText+4) v

def short (r : RegMap) (v : PAddr) (d : LogFrame := .metadata) :=
  let s := (((afterLevel r v d).set 23 1).set 20 2).set 12 (formatString+1)
  let s := ((s.set 10 0x0200000000000000).set 19 (formatString+2)).set 10 (KA.serialPort+2)
  ((s.set 11 (formatString+2)).set 12 2).set 1 literalPC

def colonRequest (r : RegMap) (v : PAddr) (d : LogFrame := .metadata) :=
  WriteStr.requestAt (short r v d) (formatString+2) 2 0x3a

variable {img : Image} {st : Bytes} {rest : Memory}

theorem shortRun (r : RegMap) (v : PAddr) (data : Separator img)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) (d : LogFrame := .metadata) :
    Early.run returnPC (frame (afterLevel r v d) st rest) literalSites Allocation.imageBank =
      some (writerPC,frame (short r v d) st rest) := by
  have enter : Early.run returnPC (frame (afterLevel r v d) st rest) literalSites Allocation.imageBank =
      Early.run (rv_pc% KA.fmtWrite [37]) (frame ((afterLevel r v d).set 23 1) st rest)
        (literalSites.drop 2) Allocation.imageBank := by kernel_rfl
  rw [enter]
  dsimp only [literalSites,List.drop]
  rw [load .lbu 20 19 0 (formatString+1) (rv_pc% KA.fmtWrite [38]) (data.size.word ro)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem separatorArgs {m : Memory} (r : RegMap) (v : PAddr) (h : Separator img)
    (ro : ReadOnly img m) (d : LogFrame := .metadata) :
    WriteStr.Args Allocation.imageBank m (short r v d) [0x3a,0x20] := by
  refine ⟨by kernel_rfl,?_⟩
  unfold WriteStr.limit
  rw [show (short r v d).get 11 = formatString+2 by kernel_rfl,
    show (short r v d).get 12 = 2 by kernel_rfl, BitVec.add_comm (2 : PAddr)]
  change readable Allocation.imageBank m (formatString+4) (formatString+2) [0x3a,0x20]
  exact ⟨by decide +kernel,by decide +kernel,h.colon.word ro,
    by decide +kernel,by decide +kernel,h.space.word ro,by rfl⟩

end M0.Runtime.Format.Console
