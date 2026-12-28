import M0.Runtime.Format.RecordAt
import Batteries.Tactic.OpenPrivate

/-! One level deeper in the formatter. This time the leading tag
is a short literal length. The call reuses the writer and the loop. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)
open Metadata (message argArray)
open private M0.Runtime.Format.skip from M0.Runtime.Format.Argument

set_option maxHeartbeats 6200000
set_option maxRecDepth 65536

def innerSP := localSP - 0x70
def innerSites : List Site := rv_sites% snapshot [KA.fmtWrite+0x6c,literalPC]
def innerPath := entrySites ++ (tags ++ (innerSites ++ writer))

def innerSaved (r : RegMap) (st : Bytes) := pushAll r st saved 14
def innerRegs (r : RegMap) :=
  ((((r.set 2 innerSP).set 8 argArray).set 9 vtable).set 11 0).set 18 (KA.serialPort+2)

def innerTag (r : RegMap) :=
  let s := (((innerRegs r).set 20 48).set 23 0).set 21 writerPC
  (((s.set 22 0x80).set 10 0x60000000).set 24 0xc0).set 25 0x60000020

def innerCall (r : RegMap) :=
  let s := (((innerTag r).set 10 0x3000000000000000).set 19 (message+1)).set 10 (KA.serialPort+2)
  ((s.set 11 (message+1)).set 12 48).set 1 literalPC

def innerRequest (r : RegMap) :=
  let t := (((innerCall r).set 13 (message+1)).set 10 0x44424000).set 12 (message+49)
  ((t.set 17 0x4442434e).set 16 2).set 10 0x49

variable {img : Image} {st : Bytes} {rest : Memory} {r : RegMap}

theorem innerEntry (sp : r.get 2 = localSP) (a0 : r.get 10 = KA.serialPort+2)
    (a1 : r.get 11 = vtable) (a3 : r.get 13 = argArray) :
    Early.run KA.fmtWrite (frame r st rest) entrySites Allocation.imageBank =
      some (tagPC,frame (innerRegs r) (innerSaved r st) rest) := by
  let q := (((r.set 2 localSP).set 10 (KA.serialPort+2)).set 11 vtable).set 13 argArray
  have step : Early.run KA.fmtWrite (frame q st rest) entrySites Allocation.imageBank =
      some (tagPC,frame (innerRegs q) (innerSaved q st) rest) := by
    dsimp only [q,entrySites]
    rw [Node.core (KA.fmtWrite+2) 2 innerSP,
      save innerSP 1 0x68 (KA.fmtWrite + 4) 0x3d08,
      save innerSP 8 0x60 (KA.fmtWrite + 6) 0x3d00,
      save innerSP 9 0x58 (KA.fmtWrite + 8) 0x3cf8,
      save innerSP 18 0x50 (KA.fmtWrite + 10) 0x3cf0,
      save innerSP 19 0x48 (KA.fmtWrite + 12) 0x3ce8,
      save innerSP 20 0x40 (KA.fmtWrite + 14) 0x3ce0,
      save innerSP 21 0x38 (KA.fmtWrite + 16) 0x3cd8,
      save innerSP 22 0x30 (KA.fmtWrite + 18) 0x3cd0,
      save innerSP 23 0x28 (KA.fmtWrite + 20) 0x3cc8,
      save innerSP 24 0x20 (KA.fmtWrite + 22) 0x3cc0,
      save innerSP 25 0x18 (KA.fmtWrite + 24) 0x3cb8]
    kernel_rfl
  dsimp only [q] at step
  rw [set_known _ _ _ sp,set_known _ _ _ a0,set_known _ _ _ a1,set_known _ _ _ a3] at step
  exact step

theorem innerSelect (arg : r.get 12 = message) (data : Tables img)
    (size : Literal img message 1 48) (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run tagPC (frame (innerRegs r) st rest) (tags ++ innerSites) Allocation.imageBank =
      some (writerPC,frame (innerCall r) st rest) := by
  have step : Early.run tagPC (frame (innerRegs (r.set 12 message)) st rest)
      (tags ++ innerSites) Allocation.imageBank =
      some (writerPC,frame (innerCall (r.set 12 message)) st rest) := by
    dsimp only [tags,List.cons_append,List.nil_append]
    rw [load .lbu 20 12 0 message (KA.fmtWrite+0x2a) (size.word ro),
      M0.Runtime.Format.skip (KA.fmtWrite+0x2e),Node.core (KA.fmtWrite+0x30) 23 0,
      load .ld 21 9 24 (vtable+24) (KA.fmtWrite+0x34) (data.writer.word ro)]
    show Early.run _ _ _ _ = some _
    kernel_rfl
  rw [set_known _ _ _ arg] at step
  exact step

theorem innerWriter (r : RegMap) (first : Literal img (message+1) 1 0x49)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run writerPC (frame (innerCall r) st rest) writer Allocation.imageBank =
      some (requestPC,frame (innerRequest r) st rest) := by
  have setup : Early.run writerPC (frame (innerCall r) st rest) writer Allocation.imageBank =
      Early.run (writerPC+0x10) (frame ((((((innerCall r).set 13 (message+1)).set 10 0x44424000).set 12
        (message+49)).set 17 0x4442434e).set 16 2) st rest) (writer.drop 6) Allocation.imageBank :=
    by kernel_rfl
  rw [setup]
  dsimp only [writer,List.drop]
  rw [load .lbu 10 13 0 (message+1) requestPC (first.word ro)]
  rfl

theorem innerLive (r : RegMap) :
    Live literalPC (innerRequest r) (message+1) (message+49) 0x49 := by
  constructor <;> kernel_rfl

end M0.Runtime.Format.Console
