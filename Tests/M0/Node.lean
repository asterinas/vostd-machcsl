import M0.DeviceTree.Node.ChildUtf8
import M0.DeviceTree.Node.Validated

/-! Exercise the root-property conditions with tiny, structurally valid
device trees. The generated images only model the UTF-8 mask slot.
These tests do not claim the fixtures are bootable kernels. -/

namespace Tests.Node
open MachCSL M0 M0.Early M0.Runtime M0.Runtime.Node.Property M0.Runtime.Node.Descendant
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private def word (n : Nat) := [n >>> 24, n >>> 16, n >>> 8, n].map (· % 256)

private def fixture (key : Fdt.Name) (gap : List Nat := []) : M0.File :=
  let body := word 1 ++ word 0 ++ word 3 ++ word 1 ++ word 0 ++ [42,0,0,0] ++
    word 3 ++ word 0 ++ word (key.length + 1) ++ gap ++
    word 1 ++ Fdt.ascii "cpus" ++ word 0 ++ word 2 ++
    word 1 ++ Fdt.ascii "memory" ++ [0,0] ++ word 2 ++ word 2 ++ word 9
  let strings := key ++ [0] ++ Fdt.ascii "model" ++ [0]
  let off := 56 + body.length
  let size := off + strings.length
  let header := [0xd00dfeed,size,56,off,40,17,16,0,strings.length,body.length].flatMap word
  let bytes := header ++ List.replicate 16 0 ++ body ++ strings
  ⟨size,[bytes.reverse.foldl (fun w b => (w <<< 8) + b) 0]⟩

private def image (mask : Nat) : M0.Image :=
  let addr := initRoPA.toNat + M0.Runtime.Ascii.maskOffset
  ⟨⟨8,[mask]⟩,0,[⟨0,addr,addr,8,8,4,8⟩]⟩

private def correct := image 0x8080808080808080
private def short := fixture (List.replicate 15 97)
private def wide := fixture (List.replicate 16 97)
private def multiple := fixture (List.replicate 80 97)
private def nop := fixture (Fdt.ascii "reg") (word 4)

example : (Fdt.parse short).isSome ∧ (Fdt.parse wide).isSome ∧
    (Fdt.parse multiple).isSome ∧ (Fdt.parse nop).isSome := by decide +kernel

example : rootShape short = true := by decide +kernel
example : supportedRoot (image 0) short = true := by decide +kernel
example : rootShape wide = false := by decide +kernel
example : supportedRoot correct wide = true := by decide +kernel
example : supportedRoot correct multiple = true := by decide +kernel
example : supportedRoot (image 0x8080808080808000) wide = false := by decide +kernel
example : supportedRoot correct (fixture [128]) = false := by decide +kernel
example : supportedRoot correct nop = false := by decide +kernel

example : HasChild multiple ∧ SupportedKeys correct multiple :=
  (supportedRoot_ok (img := correct) (dt := multiple) (by decide +kernel)).2

example : boundary wide 8 (Fdt.word wide 36 / 4) = some 36 := by decide +kernel
example : childName wide 36 = some (Fdt.ascii "cpus") := by decide +kernel
example : supportedChild correct wide = true := by decide +kernel
example : supportedChild correct nop = false := by decide +kernel

private def nonAscii := fixture (Fdt.ascii "reg") (word 1 ++ [129,0,0,0] ++ word 2)
example : (Fdt.parse nonAscii).isSome := by decide +kernel
example : supportedRoot correct nonAscii = true := by decide +kernel
example : supportedChild correct nonAscii = false := by decide +kernel

end Tests.Node
