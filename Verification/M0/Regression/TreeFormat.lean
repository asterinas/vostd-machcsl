import M0.DeviceTree.Format.Aliases
import M0.DeviceTree.Format.Canonical
import M0.Safety.Launch
import Verification.M0.Regression.Bytes

/-! Small independent witnesses for the selected wire profile and for
the distinction between syntax, direct lookup and resource extraction. -/
namespace M0.TreeFormatChecks
open MachCSL M0.Runtime Fdt.Format
open M0.Regression (nodeBytes word zeroField)

set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

private def empty : ByteArray := ByteArray.empty
private def keys := "p\x00q\x00".toUTF8
private def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
private def nop := word 4
private def p := zeroField 1 0
private def q := zeroField 0 2
private def child := nodeBytes "x@0" empty
private def target := nodeBytes "target" empty

private def blob (bytes : ByteArray) (names : ByteArray := keys)
    (map : ByteArray := zeros 16) : File :=
  let start := 40 + map.size
  let strings := start + bytes.size
  let words := [0xd00dfeed,strings+names.size,start,strings,40,17,16,0,names.size,bytes.size]
  Binary.File.pack (words.foldl (fun raw v => raw ++ word v) empty ++ map ++ bytes ++ names)

private def root (inner : ByteArray) := blob (nodeBytes "" inner ++ word 9)

private def noDevices := blob (nodeBytes "" empty ++ word 9) empty

theorem independent :
    check noDevices = true ∧ placed noDevices 8 = true ∧ placed noDevices 12 = false ∧
    Library.query noDevices "chosen" = some .missing ∧ (bootResources noDevices).isNone = true := by
  decide +kernel

private def withPadding :=
  blob (nop ++ nodeBytes "" (nop ++ p ++ nop ++ q ++ nop ++ child ++ nop ++ target ++
    nop ++ nop) ++ word 9)

theorem placement :
    check withPadding = true ∧ check (root (child ++ p)) = false ∧
    check (root (p ++ nop ++ p)) = false ∧ check (root (child ++ nop ++ child)) = false ∧
    check (root (p ++ nodeBytes "p" empty)) = false ∧
    check (root (p ++ nodeBytes "p@0" empty)) = true ∧
    check (root (nodeBytes "" empty)) = false ∧ check (root (zeroField 0 4)) = false ∧
    check (blob (nodeBytes "x" empty ++ word 9)) = false ∧
    check (blob (nodeBytes "" empty ++ nop ++ word 9)) = false ∧
    check (blob (nodeBytes "" empty ++ word 9 ++ word 9)) = false ∧
    check (blob (nodeBytes "" empty)) = false := by decide +kernel

private def entry (base size : Nat) := word 0 ++ word base ++ word 0 ++ word size
private def reserved (map : ByteArray) := blob (nodeBytes "" empty ++ word 9) empty map

theorem reservations :
    check (reserved (entry 16 16 ++ entry 32 1 ++ zeros 16)) = true ∧
    check (reserved (entry 16 16 ++ entry 31 2 ++ zeros 16)) = false ∧
    check (reserved (entry 16 16)) = false ∧
    check (reserved (word 0xffffffff ++ word 0xffffffff ++ word 0 ++ word 2 ++ zeros 16)) =
      false := by decide +kernel

open Fdt (ascii) in
theorem names :
    nodeName (ascii "ethernet@1,0") = true ∧ nodeName (ascii "a@") = false ∧
    nodeName (ascii "a@1@0") = false ∧ nodeName (ascii "0a") = false ∧
    nodeName (ascii "a#b") = false ∧ propertyName (ascii "a?#") = true ∧
    propertyName (ascii "a@1") = false ∧ nodeName (List.replicate 31 97) = true ∧
    nodeName (List.replicate 32 97) = false ∧ propertyName (List.replicate 32 97) = false := by
  decide +kernel

/-- Offsets are absolute file offsets. Initial and final NOPs are
consumed. A NOP between properties exits the contiguous root loop.
The same pattern in a skipped child reaches the final assertion. -/
theorem direct :
    Library.query (root (nop ++ p ++ target ++ nop)) "target" = some (.found 84) ∧
    Library.query (root (p ++ nop ++ q ++ target)) "target" =
      some (.stopped ⟨80,84,.property⟩) ∧
    Library.query (root (nodeBytes "x" (nop ++ p) ++ target)) "target" =
      some (.unexpected ⟨72,76,.property⟩) ∧
    Library.query (root (nodeBytes "x" (p ++ nop ++ nop) ++ target)) "target" =
      some (.found 100) ∧
    Library.query (root (child ++ target)) "x" = some (.found 64) ∧
    Library.query (root (child ++ target)) "x@1" = some .missing ∧
    Library.query (root (target ++ nop ++ child)) "target" = some (.found 64) := by
  decide +kernel

private def iterators (content : ByteArray) : Option (List Fdt.Name × Nat × Option Nat) := do
  let doc ← decode (root (nodeBytes "bus" content))
  let (node,batch) ← Library.inspect doc "bus"
  match batch with
  | .complete children =>
    return (node.props.reverse.map Prod.fst,children.length,none)
  | .stopped i => return (node.props.reverse.map Prod.fst,0,some i)
  | _ => none

/-- The property iterator tolerates a gap that interrupts the child
iterator's property loop. Direct sibling gaps are skipped by children(). -/
theorem iterated :
    iterators (p ++ nop ++ q ++ child) = some ([Fdt.ascii "p",Fdt.ascii "q"],0,some 92) ∧
    iterators (nop ++ p ++ q ++ nop ++ child ++ nop ++ target ++ nop) =
      some ([Fdt.ascii "p",Fdt.ascii "q"],2,none) ∧
    iterators (nodeBytes "child" (nop ++ p)) = none := by decide +kernel

/-- A property named p in /aliases cannot match the literal slash
in an absolute /p request, even when /aliases is found first. -/
private def hasAliases := root (nodeBytes "aliases" p ++ target)

theorem absolute :
    (decode hasAliases).map (fun doc => Library.absolute doc (Fdt.ascii "p")) =
      some .absent ∧
    (decode hasAliases).map (fun doc => Library.absolute doc (Fdt.ascii "target")) =
      some (.found 96) := by constructor <;> kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``check_iff,``root_strip_iff,``project_strip,``MapAt.disjoint,``Valid.parse,
      ``bootResources_eq,``Library.skip_iff,``Library.seek_child,``Library.query_total,
      ``Library.compatible,``Library.absolute_eq,``absolute,
      ``Library.Inventory.complete_iff,``Library.properties_strip,``iterated,
      ``independent,``placement,``reservations,``names,``direct] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.TreeFormatChecks
