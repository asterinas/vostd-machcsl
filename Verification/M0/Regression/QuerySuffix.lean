import Verification.M0.GuardedQueries
import Verification.M0.Regression.ChildSource

/-! Same root prefix through /chosen. Replace NOPs with a nested, unrelated
device subtree. Ordinary masked equality fails. The source proof guards
against all loads from the inserted region. -/
namespace M0.QuerySuffix
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks
open M0.Artifact (image)
open Traversal.Fields

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def device := nodeBytes "soc" (nodeBytes "bus@0"
  (nodeBytes "timer@1000" (zeroField 8 0) ++ nodeBytes "serial@2000" ByteArray.empty))

private def edit (data : ByteArray) (before : Nat := 8) : File := Id.run do
  let dt := IndependentSource.tree
  let bytes := rawBytes dt
  let pos := Fdt.word dt 8 + Fdt.word dt 36 - before
  let f := Binary.File.pack (bytes.extract 0 pos ++ data ++ bytes.extract pos dt.size)
  return Edit.write (Edit.write (Edit.write f 4 4 f.size)
    12 4 (Fdt.word dt 12 + data.size)) 36 4 (Fdt.word dt 36 + data.size)

elab "query_suffix% " n:num : term => do
  let fill := (List.range (device.size / 4)).foldl (fun xs _ => xs ++ word 4) ByteArray.empty
  return fileExpr (if n.getNat == 0 then edit fill else
    if n.getNat == 1 then edit device else edit fill 24)

def source : File := query_suffix% 0
def target : File := query_suffix% 1
def hidden : File := query_suffix% 2
def suffix : Hole := ⟨Fdt.word source 8 + Fdt.word source 36 - 8 - device.size,device.size⟩

example : Observed.sameLayout source target = false := by kernel_rfl
example : accepts source target [suffix] = true := by kernel_rfl
example : accepts source hidden [suffix] = false := by kernel_rfl

check_guarded_query source, arguments hiding [suffix] as args
check_guarded_query source, initramfs hiding [suffix] as rd

theorem reuse {dt : File} (ok : accepts source dt [suffix] = true) :
    argumentRun dt args.blocks ∧ initrdRun dt rd.blocks :=
  ⟨args.reuse ok,rd.reuse ok⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for proof in [``args,``rd,``reuse,``Queries.Saved.reuse] do
    unless ← Archive.permitted allowed proof do throwError "{proof} added proof dependencies"

end M0.QuerySuffix
