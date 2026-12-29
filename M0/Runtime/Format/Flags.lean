import M0.Code.Advance
import M0.Runtime.Format.Body

/-! Decode the long argument tag in the metadata log and recover the
formatting flags. The mask selects the lower-hexadecimal callback. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)
open Metadata (message argArray)

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

def rangePC := KA.fmtRange
def hexPC := KA.fmtLowerHex
def flagsPC := rv_pc% KA.fmtWrite [55]
def fieldsPC := rv_pc% KA.fmtWrite [113]

def longTag : List Site := atTag ++ rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtWrite [52]),flagsPC]
def flags : List Site := rv_sites% KA.formatSnapshot [flagsPC,(rv_pc% KA.fmtWrite [71])] ++
  rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtWrite [98]),(rv_pc% KA.fmtWrite [101])] ++
  rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtWrite [106]),(rv_pc% KA.fmtWrite [110])]
def fields : List Site := rv_sites% KA.formatSnapshot [fieldsPC,(rv_pc% KA.fmtWrite [124])]
def rangeEntry : List Site := rv_sites% KA.formatSnapshot [rangePC,rv_next% rangePC [9]] ++
  rv_sites% KA.formatSnapshot [rv_next% rangePC [16],rv_next% rangePC [19]]
def hexEntry : List Site := rv_sites% KA.formatSnapshot [hexPC,rv_next% hexPC [5]]
def rangePath := afterText ++ (longTag ++ (flags ++ (fields ++ (rangeEntry ++ hexEntry))))

structure FlagBytes (img : Image) (d : LogSite := .metadata) : Prop where
  tag : Literal img (tagAt d) 1 0xc1
  lo : Literal img (tagAt d+1) 1 0x20
  m1 : Literal img (tagAt d+2) 1 0
  m2 : Literal img (tagAt d+3) 1 0
  hi : Literal img (tagAt d+4) 1 0x62

def returned (r : RegMap) (v : PAddr) (d : LogSite := .metadata) := sent (innerRequest r d) (tagAt d) v

def longRegs (r : RegMap) (v : PAddr) (d : LogSite := .metadata) :=
  let s := (((returned r v d).set 19 (tagAt d)).set 20 0xc1).set 12 (tagAt d)
  ((((s.set 10 0xc100000000000000).set 19 (tagAt d+1)).set 10 1).set 11 0x60000020)

def flagRegs (r : RegMap) (v : PAddr) (d : LogSite := .metadata) :=
  let s := ((((longRegs r v d).set 10 0).set 11 0).set 13 0x62).set 14 0x20
  let s := (((s.set 10 0).set 11 0).set 13 0x62000000).set 10 0x20
  let s := (((s.set 11 0x62000000).set 11 0x62000020).set 19 (tagAt d+5)).set 10 0
  (((((s.set 12 0).set 10 0).set 13 0).set 10 0).set 10 0).set 10 0

variable {img : Image} {st : Bytes} {rest : Memory}

theorem longRun (r : RegMap) (v : PAddr) {d : LogSite} (data : FlagBytes img d)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run literalPC (frame (returned r v d) st rest) (afterText ++ longTag) Allocation.imageBank =
      some (flagsPC,frame (longRegs r v d) st rest) := by
  have prepare : Early.run literalPC (frame (returned r v d) st rest) afterText Allocation.imageBank =
      some ((rv_pc% KA.fmtWrite [37]),frame ((returned r v d).set 19 (tagAt d)) st rest) := by cases d <;> kernel_rfl
  apply chain prepare
  dsimp only [longTag,atTag,List.cons_append,List.nil_append]
  rw [load .lbu 20 19 0 (tagAt d) (rv_pc% KA.fmtWrite [38]) (data.tag.word ro)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem flagRun (r : RegMap) (v : PAddr) {d : LogSite} (data : FlagBytes img d)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run flagsPC (frame (longRegs r v d) st rest) flags Allocation.imageBank =
      some (fieldsPC,frame (flagRegs r v d) st rest) := by
  dsimp only [flags,List.cons_append,List.nil_append]
  rw [load .lbu 10 12 2 (tagAt d+2) (rv_next% flagsPC [1]) (data.m1.word ro),
      load .lbu 11 12 3 (tagAt d+3) (rv_next% flagsPC [2]) (data.m2.word ro),
      load .lbu 13 12 4 (tagAt d+4) (rv_next% flagsPC [3]) (data.hi.word ro),
      load .lbu 14 12 1 (tagAt d+1) (rv_next% flagsPC [4]) (data.lo.word ro)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

end M0.Runtime.Format.Console
