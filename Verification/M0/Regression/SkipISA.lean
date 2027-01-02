import Verification.M0.Regression.ISAString
import Verification.M0.Regression.Bytes
import Verification.M0.SelectedParts
import M0.Certificates.Family.Traversal.Fields.Spec
import M0.Certificates.Family.Queries.SkipFeature.Delimiter.Wide

/-! Exercise the actual extension initializer, including the return
to extensionInit after a structural search and the subsequent scans. -/
namespace M0.VirtualQueries
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

-- Keep the CPU and property layout, but replace the last two bytes
-- of the final extension name by a valid UTF-8 character. This input
-- is outside the direct ASCII contract and changes the high mask.
elab "utf8_isa%" : term => do
  let some h := (Traversal.Fields.isa dt1)[0]? | throwError "Missing ISA property"
  unless h.size > 3 && dt1.byte (h.start+h.size-1) == 0 do throwError "No final NUL"
  return M0.Regression.fileExpr (Edit.write dt1 (h.start+h.size-3) 2 0xC3A9)

def utf8Tree : File := utf8_isa%

theorem rejected : ISAString.one.measure image utf8Tree (proposalBudget utf8Tree.size)
    (extensions.target utf8Tree) = none := by kernel_rfl

elab "check_extension_return " src:ident " as " p:ident ", " h:ident : command => do
  let (_,used) ← selectedProof src p h
  let info ← getConstInfo (← resolveGlobalConstNoOverload p)
  unless used && info.type.isConstOf ``Queries.SkipFeature.Plan do
    throwError "Expected the structural /cpus search and a checked scan fallback"

open scoped BoundedISA in
check_extension_return utf8Tree as probes, verified

theorem changedMask : probes.masks.low = ISAString.one.masks.low ∧
    probes.masks.high ≠ ISAString.one.masks.high :=
  ⟨by kernel_rfl,by decide +kernel⟩

/-- One step per child, including cpu-map, plus the final END_NODE.
None of the skip calls needs an individually checked entry. -/
theorem skipped : probes.walks = (Queries.Iterator.children utf8Tree).length + 1 ∧
    probes.singleSkips = 0 := ⟨by kernel_rfl,by kernel_rfl⟩

/-- Only cpu@0 reaches the status check. The cpu-map sibling has no
separator and does not have the three-byte stem. -/
theorem classified : probes.children =
    [{split:=true,compared:=true,cpu:=true},{split:=false,compared:=false,cpu:=false}] :=
  by kernel_rfl

/-- Each list traversal, including a missing key, uses one search.
No parser call on this fixture requires an individual entry check. -/
theorem parsed : probes.searches = [4,9,9,8] ∧ probes.singleReads = 0 ∧
    probes.strings = 2 ∧ probes.byteLoops = 2 :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

/-- The property scans are invoked as a single eligibility and payload
selection. The outer driver needs no arbitrary-length replay. The two
fixed loop edges and linked adapters still execute ordinary blocks. -/
theorem contracted : probes.usableCalls = 1 ∧ probes.fallbackBlocks = 0 :=
  ⟨by kernel_rfl,by kernel_rfl⟩

/- The local iterator can consume leading NOPs even when an earlier
library search rejects them. Exercise this contract on a structure
fragment only, with two leading NOPs and a padded child name. -/
private def fragment : File := File.pack ⟨#[
  0,0,0,4, 0,0,0,4, 0,0,0,1, 99,112,117,64,48,0,0,0,
  0,0,0,4, 0,0,0,2, 0,0,0,2]⟩

private def visit (top : Nat) (reserved : Hole) :=
  Queries.SkipFeature.Walk.decode ⟨top,0,0⟩ fragment ⟨reserved,[]⟩ fragment.size 0

theorem boundaries : visit 272 ⟨28,1⟩ = some (.child 8 24 5) ∧
    visit 264 ⟨28,1⟩ = none ∧ visit 272 ⟨12,1⟩ = none ∧ visit 272 ⟨0,1⟩ = none :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

open M0.Early M0.Mapped M0.Bare Queries.SkipFeature

/- One aligned CPU name and a 4-byte shifted name with no separator.
The prelude keeps both names beyond the mask's default memory tuple. -/
private def wideText : File :=
  File.pack (ByteArray.mk (Array.replicate 24 0) ++ "cpu@0000000000000000abcdefghijklmnop".toUTF8)

private def wideEntry (pos size : Nat) : Cut :=
  let obj : Nat := 0x1000
  let n := BitVec.ofNat 64 size
  let regs : Regs := fun i => if i == 1 then .lit (rv_pc% KA.extensionInit [156]) else
    if i == 2 then .lit (Stack.addr 0x0e00) else
    if i == 10 then .lit (Stack.addr obj) else .reg i
  let fields : Cells := [
    ⟨obj,8,.lit 0⟩,⟨obj+8,8,.lit n⟩,⟨obj+16,8,.ptr (BitVec.ofNat 64 pos)⟩,
    ⟨obj+24,8,.lit n⟩,⟨obj+32,8,.lit 0⟩,⟨obj+40,8,.lit n⟩,
    ⟨obj+48,1,.lit 64⟩,⟨obj+56,1,.lit 1⟩,⟨obj+64,1,.lit 1⟩,⟨obj+65,1,.lit 0⟩]
  Cut.freeze KA.isaNext ⟨regs,fields⟩

private def wideResult (c : Cut) : Option (Bool × Value) := do
  let (_,hit,t) ← Delimiter.Wide.invoke image wideText c
  return (hit,t.model.regs.get 11)

private def WideExecution (pos size : Nat) (hit : Bool) (len : PAddr) : Prop :=
  ∃ n a t, Queries.SkipFeature.Segment image wideText (wideEntry pos size) t n ∧
    Delimiter.Wide.invoke image wideText (wideEntry pos size) = some (a,hit,t) ∧
    t.model.regs.get 11 = .lit len

private theorem wide_execution {pos size : Nat} {hit : Bool} {len : PAddr}
    (ok : wideResult (wideEntry pos size) = some (hit,.lit len)) :
    WideExecution pos size hit len := by
  obtain ⟨⟨a,b,t⟩,call,eq⟩ := Option.bind_eq_some_iff.mp ok
  change some (b,t.model.regs.get 11) = some (hit,.lit len) at eq
  obtain ⟨rfl,res⟩ := Prod.mk.inj (Option.some.inj eq)
  obtain ⟨_,_,_,_,_,_,_,n,path⟩ := Delimiter.Wide.invoked Structural.maskCheck call
  exact ⟨n,a,t,path,call,res⟩

theorem wideBoundaries : WideExecution 24 20 true 3 ∧ WideExecution 44 16 false 16 :=
  ⟨wide_execution (by kernel_rfl),wide_execution (by kernel_rfl)⟩

theorem probesReturn : ∃ n, Feature.Verified image utf8Tree n probes.masks := by
  obtain ⟨n,h⟩ := verified
  exact ⟨n,h (Agreement.refl _ _)⟩

run_cmd do
  let some body := (← getConstInfo ``verified).value? (allowOpaque := true)
    | throwError "Missing extension search proof"
  unless body.getUsedConstants.contains ``Queries.SkipFeature.selected &&
      body.getUsedConstants.contains ``Structural.Extensions.trace &&
      body.getUsedConstants.contains ``extensions do
    throwError "Expected the virtual machine's structural extension search"
  M0.Regression.audit [``Queries.SkipFeature.resumed,``Queries.SkipFeature.Chain.completes,
      ``Queries.SkipFeature.property_verified,``Queries.SkipFeature.Lookup.invoked,
      ``Queries.SkipFeature.Walk.verified,``Queries.SkipFeature.Walk.Edge.verified,
      ``Queries.SkipFeature.Delimiter.classified,``Queries.SkipFeature.Usable.Call.node_eq,
      ``Queries.SkipFeature.Delimiter.Wide.invoked,``Queries.SkipFeature.Delimiter.Wide.stem,
      ``wideBoundaries,
      ``Queries.SkipFeature.Usable.dispatched,``Queries.SkipFeature.PropertyText.verified,
      ``rejected,``changedMask,``parsed,``skipped,``classified,``boundaries,``contracted,``probesReturn]

end M0.VirtualQueries
