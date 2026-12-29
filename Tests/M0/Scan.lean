import M0.Runtime.Metadata.ResumeScan.Link
import M0.Runtime.Metadata.Borrow.Skip.Proof

/-! Exercise complete ELF instruction paths for a partially occupied
low pool, an empty low remainder with a usable high pool, and the case
where no other allocated page remains outside the descriptor span. -/
namespace Tests.M0.Scan
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata
open M0.Runtime.Metadata.Scan
open Allocation (imageBank)
open FrameMeta (metaSP)

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

private def input (base low high : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let regs := (r.set 2 metaSP).set 23 999
  let words : List PAddr := [base,base+4096,0x80400000,low,0x104000000,high]
  let data : Borrow.Stores := (words.zipIdx.map fun (x,j) =>
      (metaSP + BitVec.ofNat 64 (40+j*8),x)) ++
    [112,120,128,136,144,200,208,216].map (fun k => (metaSP+k,0))
  data.foldr (fun p => Borrow.Skip.withEntry (physical p.1) p.2) ⟨regs,[]⟩

private def seq := seed ++ header ++ check ++ readEnd ++ clampEnd ++ readStart ++ clampStart ++ spill

private def replay (s : State) (suffixSites : List Site) := do
  let (pc,t) ← Early.run entry s (seq ++ suffixSites) imageBank
  return (pc,t.regs.get 11,t.regs.get 12,t.regs.get 23,t.regs.get 24)

private def twoPools : List Site :=
  tests ++ endTest ++ nextEnd ++ minEnd ++ nextStart ++ bump

example : replay (input 0x80401000 0x80404000 0x104000000)
    (leftTest ++ chooseLeft ++ Metadata.Scan.finish) =
    some (Claim.fromUnused,0x80400000,0x80401000,1,16) := by kernel_rfl

example : replay (input 0x80400000 0x80404000 0x104000000)
    (tests ++ chooseRight ++ Metadata.Scan.finish) =
    some (Claim.fromUnused,0x80401000,0x80404000,2,16) := by kernel_rfl

example : replay (input 0x80400000 0x80401000 0x104004000)
    (twoPools ++ tests ++ chooseRight ++ Metadata.Scan.finish) =
    some (Claim.fromUnused,0x104000000,0x104004000,2,32) := by kernel_rfl

example : (replay (input 0x80400000 0x80401000 0x104000000)
    (twoPools ++ tests ++ endTest ++ empty)).map Prod.fst =
    some emptyPC := by kernel_rfl

/- Carry the caller's registers and inject only the success tag from
the returned segment. Run the real re-entry instructions. -/
private def resumeLeft (low : PAddr) (suffixSites : List Site) := do
  let s := input 0x80401000 low 0x104000000
  let (_,first) ← Early.run entry s (seq ++ leftTest ++ chooseLeft ++ Metadata.Scan.finish) imageBank
  let returned := Borrow.Skip.withEntry (physical (metaSP+224)) 0 first
  let (pc,t) ← Early.run returnPC returned
    (ResumeScan.unpack ++ header ++ ResumeScan.fetch ++ suffixSites) imageBank
  return (pc,t.regs.get 11,t.regs.get 12,t.regs.get 23,t.regs.get 24)

example : resumeLeft 0x80404000 (retain ++ call) =
    some (Claim.fromUnused,0x80402000,0x80404000,2,16) := by kernel_rfl

example : (resumeLeft 0x80402000 (ResumeScan.miss ++ check ++ readEnd ++ clampEnd ++
    readStart ++ spill ++ tests ++ endTest ++ empty)).map Prod.fst =
    some emptyPC := by kernel_rfl

end Tests.M0.Scan
