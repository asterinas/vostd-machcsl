import M0.Runtime.Metadata.SegmentSites

/-! Six I-type instructions differ between the five ELF copies:
five loads of the two published limits and the vtable ADDI. Keep
the shared instructions from the early allocator and replace only
these rows, including their decoded actions. -/
namespace M0.Runtime.Metadata.SegmentKind
open MachCSL M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def limitImm : SegmentKind → BitVec 12
  | .kernel => 0x5de
  | .metaPage => 0x3b0
  | .reserved => 0x182
  | .unusable => -0xac
  | .early => -0x2da

def startImm (q : SegmentKind) : BitVec 12 := q.limitImm - 0x40

private def window : Binary.Snapshot :=
  [⟨(base .kernel+44).toNat,4,0x5de73683⟩,
   ⟨(base .kernel+116).toNat,4,0x59e7b883⟩,
   ⟨(base .kernel+126).toNat,4,0x5de73883⟩,
   ⟨(base .kernel+172).toNat,4,0x78088893⟩,
   ⟨(base .kernel+248).toNat,4,0x59e7bf03⟩,
   ⟨(base .kernel+260).toNat,4,0x5de73f03⟩,
   ⟨(base .metaPage+44).toNat,4,0x3b073683⟩,
   ⟨(base .metaPage+116).toNat,4,0x3707b883⟩,
   ⟨(base .metaPage+126).toNat,4,0x3b073883⟩,
   ⟨(base .metaPage+172).toNat,4,0x58288893⟩,
   ⟨(base .metaPage+248).toNat,4,0x3707bf03⟩,
   ⟨(base .metaPage+260).toNat,4,0x3b073f03⟩,
   ⟨(base .reserved+44).toNat,4,0x18273683⟩,
   ⟨(base .reserved+116).toNat,4,0x1427b883⟩,
   ⟨(base .reserved+126).toNat,4,0x18273883⟩,
   ⟨(base .reserved+172).toNat,4,0x38488893⟩,
   ⟨(base .reserved+248).toNat,4,0x1427bf03⟩,
   ⟨(base .reserved+260).toNat,4,0x18273f03⟩,
   ⟨(base .unusable+44).toNat,4,0xf5473683⟩,
   ⟨(base .unusable+116).toNat,4,0xf147b883⟩,
   ⟨(base .unusable+126).toNat,4,0xf5473883⟩,
   ⟨(base .unusable+172).toNat,4,0x18688893⟩,
   ⟨(base .unusable+248).toNat,4,0xf147bf03⟩,
   ⟨(base .unusable+260).toNat,4,0xf5473f03⟩]

def fields : SegmentKind → List Site
  | .early => []
  | .kernel => rv_sites% window
      [base .kernel+44,base .kernel+48,
       base .kernel+116,base .kernel+120,
       base .kernel+126,base .kernel+130,
       base .kernel+172,base .kernel+176,
       base .kernel+248,base .kernel+252,
       base .kernel+260,base .kernel+264]
  | .metaPage => rv_sites% window
      [base .metaPage+44,base .metaPage+48,
       base .metaPage+116,base .metaPage+120,
       base .metaPage+126,base .metaPage+130,
       base .metaPage+172,base .metaPage+176,
       base .metaPage+248,base .metaPage+252,
       base .metaPage+260,base .metaPage+264]
  | .reserved => rv_sites% window
      [base .reserved+44,base .reserved+48,
       base .reserved+116,base .reserved+120,
       base .reserved+126,base .reserved+130,
       base .reserved+172,base .reserved+176,
       base .reserved+248,base .reserved+252,
       base .reserved+260,base .reserved+264]
  | .unusable => rv_sites% window
      [base .unusable+44,base .unusable+48,
       base .unusable+116,base .unusable+120,
       base .unusable+126,base .unusable+130,
       base .unusable+172,base .unusable+176,
       base .unusable+248,base .unusable+252,
       base .unusable+260,base .unusable+264]

def patch (q : SegmentKind) (xs : List Site) : List Site :=
  xs.map fun x => (q.fields.find? (fun alt => alt.pc == x.pc)).getD x

end M0.Runtime.Metadata.SegmentKind
