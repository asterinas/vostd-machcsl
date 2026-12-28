import M0.Memory.FrameMeta.Extrema.Boot
import M0.Runtime.LowerHex.Link
import M0.Runtime.WriteStr.Link

/-! Exercise the linked routines independently of the boot fixture. -/
namespace Tests.M0.Contracts
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Regions.Normalize M0.FrameMeta.Extrema

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

example : LowerHex.Encoding 0 [0x30] := .last (by decide)

example : LowerHex.Encoding 0x1af [0x66,0x61,0x31] :=
  .more (by decide) (.more (by decide) (.last (by decide)))

example :
    let out := LowerHex.deposit (fun _ => 0xcc) 16 [0x66,0x61,0x31]
    [out 12,out 13,out 14,out 15,out 16] = [0xcc,0x31,0x61,0x66,0xcc] := by
  decide +kernel

/-- Even with an empty memory and an unconstrained a1, the linked writer
can immediately return when a2 is zero. -/
example (r : RegMap) (bank : RamBank) (z : r.get 12 = 0) :
    Early.run WriteStr.writerLayout.entry ⟨r,[]⟩ WriteStr.writerLayout.empty bank =
      some (jumpPc (r.get 1),⟨r.set 10 0,[]⟩) :=
  WriteStr.linked.empty _ _ z

private def head : List Region := [⟨0x1000,0x1000,8⟩]
private def tail : List Region := [⟨0x4000,0x2000,4⟩,⟨0x9000,0x1000,6⟩]

private def putRow (vs : Bytes) (off : Nat) (x : Region) : Bytes :=
  write (write (write vs off 8 x.start) (off+8) 8 x.size) (off+16) 1 x.tag

private def mem : Memory :=
  let vs := putRow (fun _ => 0) 0x38 head[0]
  let vs := putRow (putRow vs (0x38+24) tail[0]) (0x38+48) tail[1]
  [Metadata.table (write vs 0x3038 8 3)]

private theorem table : Metadata.PublishedTable mem (head ++ tail) := by
  refine ⟨by unfold Report.Word; kernel_rfl,?_⟩
  intro i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ =>
    exact ⟨by unfold Report.Word; kernel_rfl, by unfold Report.Word; kernel_rfl,
      by unfold Report.Word; kernel_rfl⟩

private theorem bounds : Bounds 0x1000 0x2000 tail := by
  refine ⟨by decide,by decide,?_,⟨?_,?_⟩⟩
  · simp only [tail,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl) <;> decide
  · simp only [tail,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl) <;> unfold validEntry <;> decide
  · decide +kernel

/-- The trailing masked record ends at 0xa000. Only the preceding
tracked record should update the high accumulator. -/
example (a : Pass) (r : RegMap)
    (live : Live a r (cursor 1) (limit (cursor 1) tail) 0x1000 0x2000) :
    ∃ q path, Saved r q ∧
      Live a q (limit (cursor 1) tail) (limit (cursor 1) tail) 0x1000
        (match a with | .low => 0x2000 | .high => 0x6000) ∧
      Early.run a.entry ⟨r,mem⟩ path Allocation.imageBank = some (a.finish,⟨q,mem⟩) := by
  obtain ⟨q,path,_,saved,done,ran⟩ :=
    published (head := head) (xs := tail) (by decide) table a bounds (by decide) live
  exact ⟨q,path,saved,by cases a <;> exact done,ran⟩

namespace Relink
open M0.Runtime.Format.Console

/- Move the code by one page and the table by two. Raising AUIPC's
upper immediate by one page accounts for the relative displacement.
This is a synthetic link test. Only Verification.M0 checks the ELF. -/
private def pc := hexLayout.entry + 0x1000
private def bytes : Binary.Snapshot :=
  [⟨pc.toNat,64,digitBytes[0].bytes + 0x1000⟩]

private def moved : LowerHex.Layout :=
  ⟨pc,hexLayout.table+0x2000,hexLayout.prefixAddr+0x1000,hexLayout.pad+0x1000⟩

private def movedCode : LowerHex.Code where
  setup := rv_sites% bytes [pc,pc+12]
  loop := rv_sites% bytes [pc+12,pc+34]
  call := rv_sites% bytes [pc+34,pc+64]
  lut := ⟨hexCode.lut.hi + 1,hexCode.lut.lo⟩
  text := hexCode.text
  callee := hexCode.callee

example : LowerHex.Linked moved movedCode := by
  constructor <;> kernel_rfl

example : ¬ LowerHex.Linked { moved with table := hexLayout.table+0x1000 } movedCode :=
  fun h => (by decide +kernel : movedCode.lut.addr pc ≠ hexLayout.table+0x1000) h.table

end Relink

end Tests.M0.Contracts
