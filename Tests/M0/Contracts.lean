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

/-- An invalid pointer must not be read. An odd return address exercises
JALR's low-bit clearing. Compare the actual decoded path with fixed values. -/
example :
    let r : RegMap := fun j => if j = 1 then 0x8101 else if j = 12 then 0 else 0xff
    let result := Early.run WriteStr.writerLayout.entry ⟨r,[]⟩ WriteStr.writerLayout.empty
      Allocation.imageBank
    result.map (fun (pc,s) => (pc,s.regs.get 10,s.regs.get 11,s.mem.length)) =
      some (0x8100,0,0xff,0) := by decide +kernel

private def head : List Region := [⟨0x1000,0x1000,8⟩]
private def tail : List Region := [⟨0x4000,0x2000,4⟩,⟨0x9000,0x1000,6⟩]

private def memory (xs : List Region) : Memory :=
  [Metadata.table (Allocator.seedFor xs (fun _ => 0))]

private def mem := memory (head ++ tail)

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
example (r : RegMap) (ready : Seek .low r 0 3 0x1000) :
    ∃ q, q.get 10 = 0x1000 ∧ q.get 18 = 0x6000 ∧
      Early.run Pass.low.search ⟨r,mem⟩ (path [] head[0] tail) Allocation.imageBank =
        some ((rv_pc% KA.frameMeta [70]),⟨q,mem⟩) := by
  have rows := suffix (head := []) (xs := head ++ tail) (by decide) table
  exact full (head := []) (x := head[0]) (xs := tail) ready (by simp) rfl (by decide) rows bounds

private def atCount (n : Nat) : RegMap :=
  fun j => if j = 8 then KA.earlyInfo else if j = 11 then BitVec.ofNat 64 n else 0

private def runTo (n : Nat) (m : Memory) (ops : List Site) :=
  (Early.run guardPC ⟨atCount n,m⟩ ops Allocation.imageBank).map
    fun (pc,s) => (pc,s.regs.get 10,s.regs.get 18)

/-- The guards must branch before any access, even with no table memory. -/
example : (runTo 0 [] (guardSites.take 3)).map Prod.fst = some (rv_pc% KA.frameMeta [42]) ∧
    (runTo 513 [] (guardSites.take 2)).map Prod.fst = some oversizedPC := by
  decide +kernel

example : (runTo 2 (memory [⟨0,4096,0⟩,⟨4096,4096,3⟩])
    (guardSites ++ Pass.low.skips 2)).map Prod.fst = some (rv_pc% KA.frameMeta [42]) := by
  decide +kernel

/-- A single contributing record after a masked prefix skips both loop bodies.
The small tracked tag forces the bit-mask path in the seed search. -/
example :
    let skip : List Region := [⟨0,4096,1⟩,⟨4096,4096,6⟩]
    let last : Region := ⟨0x4000,0x3000,4⟩
    runTo 3 (memory (skip ++ [last])) (guardSites ++ path skip last []) =
      some ((rv_pc% KA.frameMeta [70]),0x4000,0x7000) := by decide +kernel

namespace Relink
open M0.Runtime.Format.Console

/- Move the code by one page and the table by two. Raising AUIPC's
upper immediate by one page accounts for the relative displacement.
This is a synthetic link test. Only Verification.M0 checks the ELF. -/
private def pc := hexLayout.entry + 0x1000
private def bytes : Binary.Snapshot :=
  let range := KA.formatSnapshot.find? (fun s =>
    s.start ≤ digitsPC.toNat && digitsPC.toNat + 64 ≤ s.start + s.size)
  let window := range.get (by decide +kernel)
  let digits := window.bytes >>> (8 * (digitsPC.toNat - window.start))
  [⟨pc.toNat,64,digits % 2^(8*64) + 0x1000⟩]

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
