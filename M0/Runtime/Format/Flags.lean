import M0.Runtime.Format.Body

/-! Decode the long argument tag in the metadata log and recover the
formatting flags. The mask selects the lower-hexadecimal callback. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)
open Metadata (message argArray)

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

def rangePC := KA.frameMeta + 0xf4 - 0x5000 + 0x606
def hexPC := rangePC + 0x2c + 0x10000 + 0x1c0
def flagsPC := KA.fmtWrite + 0x98
def fieldsPC := KA.fmtWrite + 0x13c

def rangeSnapshot : Binary.Snapshot :=
  [⟨rangePC.toNat,22,0x64c6384aa02659613498c842ee426e822ec061101⟩,
   ⟨(rangePC+0x2a).toNat,10,0x1c0080e70001009785a2⟩,
   ⟨(KA.fmtWrite+0x90).toNat,56,0xc503c531004a75134601e121002a7513005609938dc98dd58d5906e205c2052200164703004646830036458300264503c10d85e6001a7513⟩,
   ⟨(KA.fmtWrite+0x110).toNat,76,0xd1199702858a00d11b2300c11a23c82ee426e04a6718630800a40733004b95130086d68396a20692c509020a7513e90d010a7513098900e56bb305220009c7030019c503c909008a75134681⟩,
   ⟨hexPC.toNat,12,0x761761084781882eec061101⟩]

def longTag : List Site := atTag ++ rv_sites% rangeSnapshot [KA.fmtWrite+0x90,flagsPC]
def flags : List Site := rv_sites% rangeSnapshot [flagsPC,KA.fmtWrite+0xc6] ++
  rv_sites% rangeSnapshot [KA.fmtWrite+0x110,KA.fmtWrite+0x118] ++
  rv_sites% rangeSnapshot [KA.fmtWrite+0x128,KA.fmtWrite+0x134]
def fields : List Site := rv_sites% rangeSnapshot [fieldsPC,KA.fmtWrite+0x15a]
def rangeEntry : List Site := rv_sites% rangeSnapshot [rangePC,rangePC+0x16] ++
  rv_sites% rangeSnapshot [rangePC+0x2a,rangePC+0x34]
def hexEntry : List Site := rv_sites% rangeSnapshot [hexPC,hexPC+10]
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
      some (KA.fmtWrite+0x62,frame ((returned r v d).set 19 (tagAt d)) st rest) := by cases d <;> kernel_rfl
  apply chain prepare
  dsimp only [longTag,atTag,List.cons_append,List.nil_append]
  rw [load .lbu 20 19 0 (tagAt d) (KA.fmtWrite+0x66) (data.tag.word ro)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem flagRun (r : RegMap) (v : PAddr) {d : LogSite} (data : FlagBytes img d)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run flagsPC (frame (longRegs r v d) st rest) flags Allocation.imageBank =
      some (fieldsPC,frame (flagRegs r v d) st rest) := by
  dsimp only [flags,List.cons_append,List.nil_append]
  rw [load .lbu 10 12 2 (tagAt d+2) (flagsPC+4) (data.m1.word ro),
      load .lbu 11 12 3 (tagAt d+3) (flagsPC+8) (data.m2.word ro),
      load .lbu 13 12 4 (tagAt d+4) (flagsPC+12) (data.hi.word ro),
      load .lbu 14 12 1 (tagAt d+1) (flagsPC+16) (data.lo.word ro)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

end M0.Runtime.Format.Console
