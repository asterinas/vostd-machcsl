import M0.Runtime.Count

/-! Small synthetic device trees for testing without QEMU or the OSTD ELF. -/
namespace Tests.DeviceTree
open MachCSL M0 M0.Runtime

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private def word (n : Nat) := [n >>> 24, n >>> 16, n >>> 8, n].map (· % 256)
private def str (s : String) := Fdt.ascii s ++ [0]
private def pad (xs : List Nat) := xs ++ List.replicate ((4 - xs.length % 4) % 4) 0

private def keys := ["#address-cells","#size-cells","reg","device_type","status","mmu-type"]

private def prop (name : String) (xs : List Nat) :=
  let off := ((keys.takeWhile (· != name)).flatMap str).length
  word 3 ++ word xs.length ++ word off ++ pad xs

private def node (name : String) (xs : List Nat) := word 1 ++ pad (str name) ++ xs ++ word 2

private def cpu (name : String) (id : Nat) (status mmu : String) :=
  node name (prop "reg" (word id) ++ prop "device_type" (str "cpu") ++
    prop "status" (str status) ++ prop "mmu-type" (str mmu) ++ node "interrupt-controller" [])

private def fixture (last : Nat) : M0.File :=
  let ns := keys.flatMap str
  let cpus := node "cpus" (prop "#address-cells" (word 1) ++ prop "#size-cells" (word 0) ++
    cpu "cpu@2" 2 "okay" "riscv,sv48" ++ cpu "cpu@3" 3 "disabled" "riscv,sv48" ++
    cpu "cpu@4" 4 "okay" "riscv,none" ++ cpu "cpu@f" last "ok" "riscv,sv39")
  let ram := node "memory@80000000" (prop "reg" ([0,0x80000000,0,0x4000000].flatMap word))
  let body := node "" (prop "#address-cells" (word 2) ++ prop "#size-cells" (word 2) ++
    word 4 ++ cpus ++ ram) ++ word 9
  let size := 56 + body.length + ns.length
  let header := [0xd00dfeed,size,56,56+body.length,40,17,16,2,ns.length,body.length].flatMap word
  let bytes := header ++ List.replicate 16 0 ++ body ++ ns
  -- This fixture occupies one little-endian File chunk.
  ⟨bytes.length, [bytes.reverse.foldl (fun w b => (w <<< 8) + b) 0]⟩

private def board : MachineConfig := ⟨16,⟨0x80000000,0x4000000⟩⟩
private def sample := fixture 15

example : sample.size ≤ M0.chunkSize := by decide +kernel

private def sparse : Input board sample 0x83e00000 0x200000 where
  resources := ⟨board.ram,[2,15]⟩
  decoded := by decide +kernel
  placement := by decide
  distinct := by decide
  present := by
    intro id hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> decide
  supported := ⟨by constructor <;> decide +kernel,by decide,⟨Nat.le_refl _,Nat.le_refl _⟩⟩

example : sparse.config.harts = 2 ∧ (sparse.hart ⟨0,by decide⟩).val = 2 ∧
    (sparse.hart ⟨1,by decide⟩).val = 15 := by decide +kernel

example : ¬Nonempty (Input board (fixture 2) 0x83e00000 0x200000) := by
  rintro ⟨i⟩
  have dup : discover (fixture 2) = some ⟨board.ram,[2,2]⟩ := by decide +kernel
  have hn := i.distinct
  rw [Option.some.inj (i.decoded.symm.trans dup)] at hn
  exact absurd hn (by decide)

example : discover {sample with size := sample.size - 1} = none := by decide +kernel

end Tests.DeviceTree
