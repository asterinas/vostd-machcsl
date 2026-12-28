import M0.Runtime.Processors.Map

/-! Execute the short-name loop on synthetic FDT name bytes. The
counter carries nonzero upper bits to detect an unintended ADDIW.
The two controls take a different branch of the same linked code. -/

namespace Tests.CpuMap
open MachCSL M0 M0.Early M0.Runtime M0.Runtime.Allocation.Processors

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

private def mapName : File := ⟨8,[0x0070616d2d757063]⟩
private def marker : File := ⟨8,[0x0070616d40757063]⟩
private def rawCount : PAddr := 0xcafe000000000003
private def ptr := Rust.linearVA bootConfig.dtb
private def regs : RegMap :=
  let s := RegMap.set (fun _ => 0) 2 sp
  (keys (s.set 3 KA.cpuLocal)).set 8 rawCount

private def state (file : File) (length : PAddr) : State :=
  let st := write (write (fun _ => 0) 0x3e00 8 ptr) 0x3e08 8 length
  ⟨regs,Node.Cpus.memory st [Node.blob bootConfig.dtb file]⟩

private def skipped (file : File) (length : PAddr) : Bool :=
  match program.run bootConfig.ram backPC (state file length) 23 with
  | some (pf,t) => pf == KA.fdtChild && t.regs.get 1 == backPC &&
      t.regs.get 8 == rawCount && t.regs.get 10 == sp+0xe0 && t.regs.get 11 == Buffer.dst
  | none => false

example : Live regs 3 := by constructor <;> rfl
example : Fdt.cstr mapName 0 8 = some (Fdt.ascii "cpu-map") := by decide +kernel
example : skipped mapName 7 = true := by decide +kernel
example : (program.run bootConfig.ram backPC (state marker 7) 12).map Prod.fst =
    some Name.markerPC := by decide +kernel
example : (program.run bootConfig.ram backPC (state mapName 3) 14).map Prod.fst =
    some Name.comparePC := by decide +kernel
example : skipped {mapName with size := 6} 7 = false := by decide +kernel

example (dt : File) (props : List (Fdt.Name × Fdt.Field)) (a z : List Fdt.Node) :
    (a ++ ⟨Fdt.ascii "cpu-map",props⟩ :: z).filterMap (Fdt.hartId dt) =
      (a ++ z).filterMap (Fdt.hartId dt) :=
  CpuMap.omitMap dt _ rfl a z

example : ¬ CpuMap.Skippable (Fdt.ascii "cpu@7") := by unfold CpuMap.Skippable; decide +kernel
example : ¬ CpuMap.Skippable (Fdt.ascii "cpu") := by unfold CpuMap.Skippable; decide +kernel

end Tests.CpuMap
