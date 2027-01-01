import M0.DeviceTree.Format.Fill
import M0.DeviceTree.Format.Retarget
import M0.DeviceTree.Format.Canonical
import Verification.M0.Regression.RejectedRootNop
import Verification.M0.Regression.RejectedSibling
import Verification.M0.Regression.RelocatedLaunch

/-! The format checker, the direct lookup model and the existing linked
ELF proofs are evaluated on the same byte arrays. -/
namespace M0.TreeLibraryChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries Fdt.Format
open M0.FileChecks (BootFile)
open M0.RelocatedSuffix (long)
open M0.RejectedSiblingChecks (tree)
open M0.Artifact (image)
open M0.SkipComparison (site opening library selected)

local instance treeWindow : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

theorem launch :
    check RelocatedLaunch.tree = true ∧
    Library.query RelocatedLaunch.tree "chosen" = some (.found 1200) := by
  constructor <;> kernel_rfl

/-- The strict profile and the resource projection both accept the
root-gap example. The linked program reaches its missing-node branch. -/
theorem root :
    check long = true ∧ (bootResources long).isSome = true ∧
    Library.query long "cpus" = some (.found 268) ∧
    Library.query long "chosen" = some (.stopped ⟨1024,1028,.child⟩) ∧ ¬ BootFile long := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,RejectedRootNop.rejected⟩

/-- The original token positions having nonzero fill. All original
payloads, offsets and following tokens remain untouched. -/
theorem captured :
    fillIssues ConfigChecks.dt2 = some [96,312,448,684,704,756,892,972,1084,1104,1156,
      1292,1372,1608,1696,1812,1852,1976,2220,2992,4144,4316] := by kernel_rfl

/-- The captured QEMU tree contains nonzero alignment bytes. Both
QEMU cases use identical padding policy and identical resource checks. -/
theorem control :
    check ConfigChecks.dt2 = false ∧ check ConfigChecks.dt2 .opaque = true ∧
    Library.query ConfigChecks.dt2 "chosen" .opaque = some (.found 1840) := by
  refine ⟨?_,?_,by kernel_rfl⟩
  · cases h : check ConfigChecks.dt2
    · rfl
    have issues := fillIssues_clean.mpr h
    rw [captured] at issues
    contradiction
  rw [←fillIssues_checked,captured]
  rfl

theorem sibling :
    check tree = false ∧ check tree .opaque = true ∧
    (bootResources tree .opaque).isSome = true ∧
    Library.query tree "cpus" .opaque = some (.found 564) ∧
    Library.query tree "chosen" .opaque = some (.unexpected ⟨1024,1028,.child⟩) ∧
    ¬ BootFile tree := by
  refine ⟨?_,?_,?_,?_,?_,RejectedSiblingChecks.rejected⟩ <;> kernel_rfl

/-- A separate zero-filled input isolates the NOP behavior from the
QEMU padding convention. It is rechecked from bytes by the kernel. -/
elab "zero_fill_sibling%" : term => do
  let some doc := decode tree .opaque | throwError "expected the CPU tree"
  let mut bytes := tree
  for tok in doc.tokens do
    if tok.zeroFill tree then continue
    let i := match tok.symbol with
      | .enter name => tok.pos+5+name.length
      | .property _ value => value.off+value.len
      | _ => 0
    bytes := Edit.write bytes i (Fdt.align4 i - i) 0
  return Regression.fileExpr bytes

def normalized : File := zero_fill_sibling%

theorem zeroFill :
    check normalized = true ∧ bootResources normalized = some ⟨⟨0x80000000,2^26⟩,[0,1]⟩ ∧
    Library.query normalized "chosen" = some (.unexpected ⟨1024,1028,.child⟩) := by
  refine ⟨?_,?_,?_⟩ <;> kernel_rfl

/-- Ignoring the padding in the original token stream exposes the
later chosen nodes. No byte array or recorded offset is rewritten. -/
theorem ignored :
    (decode long).map (fun d => Library.canonical d "chosen") = some (.found 1204) ∧
    (decode tree .opaque).map (fun d => Library.canonical d "chosen") = some (.found 1844) := by
  constructor <;> kernel_rfl

private def cpu (dt : File) :=
  Library.chosen library opening site image dt (selected dt)

theorem prefixLaunch :
    cpu RelocatedLaunch.tree = some ⟨268,Fdt.ascii "cpus",1020,1⟩ := by kernel_rfl

/-- Select a strict prefix of a successful search. The later /soc
comparison has no bearing on the earlier skip of /cpus. -/
theorem returned [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (i : Input machine RelocatedLaunch.tree pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK image = true) (mapped : pa.toNat + RelocatedLaunch.tree.size ≤ 2^39) :
    SkipEnter.Function.Agrees RelocatedLaunch.tree 1228 268 1020 ∧
    ∃ n q, FindNext.At site image RelocatedLaunch.tree 1228 268 (opening.blocks+n) q ∧
      SkipEnter.Function.Reached i image q.model (opening.blocks+n) site.stack site.cursor
        FindTail.miss 1228 1020 := by
  obtain ⟨_,_,_,walk,n,q,entry,_,run⟩ := Library.chosen_run
    (lib := library) (x := opening) (select := selected RelocatedLaunch.tree) (fill := .zero)
    TreeEndpoint.siteOK rfl SkipComparison.checked prefixLaunch i geom ok mapped
  exact ⟨walk,n,q,entry,run⟩

private def cpuCount (dt : File) : Option Nat := do
  let view ← decode dt .opaque
  let (_, .complete nodes) ← Library.inspect view "cpus" | none
  return (nodes.filter (·.named "cpu")).length

/-- The iterator over CPU children accepts the same inter-sibling NOP
that stops the earlier search when it skips the entire CPU subtree. -/
theorem counts : cpuCount ConfigChecks.dt2 = some 2 ∧ cpuCount tree = some 2 ∧
    cpuCount normalized = some 2 := by refine ⟨?_,?_,?_⟩ <;> kernel_rfl

/-- The prior /chosen lookup already covered both resource nodes.
Use its completed calls to derive the whole resource view. -/
theorem resourceViews :
    ∃ doc, Valid SkipCpusEntry.shifted doc ∧
      (Library.views doc).bind (Fdt.resources SkipCpusEntry.shifted) =
        some ⟨⟨0x80000000,0x08000000⟩,[3,0]⟩ := by
  obtain ⟨doc,endAt⟩ := Library.endpoint_sound (lib := library) (x := opening)
    (a := site) (img := image) (fill := .zero) SkipCpusEntry.resources TreeEndpoint.shifted
  have cover : (decode SkipCpusEntry.shifted).any
      (fun d => (Library.report d "chosen").coversResources) = true := by kernel_rfl
  rw [decode_iff.mpr endAt.valid] at cover
  exact ⟨doc,endAt.valid,Library.resources_visited (targetName := "chosen")
    endAt.valid SkipCpusEntry.resources cover⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``nodeAt_iff,``shapeAt_iff,``Valid.scan_decode,``Valid.probe_shape,``Valid.tree,
      ``Valid.constructor_checks,``Valid.skip_query,``Library.chosen_run,
      ``prefixLaunch,
      ``Library.cpus_agree,``Library.resources_agree,``Library.resources_visited,``counts,``resourceViews,
      ``ignored,``launch,``root,``control,``sibling,``zeroFill,``returned] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.TreeLibraryChecks
