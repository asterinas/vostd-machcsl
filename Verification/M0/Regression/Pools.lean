import Verification.M0.Regression.Board
import M0.Certificates.Family
import Verification.M0.Image

/-! Optional replay on one ELF and five synthetic two-hart DTBs.
The kernel checks the discovered resources and launch conditions.
The executable regression separately checks block and distinct PC counts. -/

namespace M0.PoolChecks
open MachCSL M0.Runtime

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

open M0.Artifact (image)
def source : File := binary_file% ".lake/m0/virt-2-64.dtb"

open Reloc.Family

private def sized (gib : Nat) := withBank source ⟨0x80000000,gib * 2^30⟩

private theorem original : Runtime.discover source =
    some ⟨⟨0x80000000,64 * 2^20⟩,[0,1]⟩ := by kernel_rfl

-- The regressions below are instances of this result for every representable bank.
theorem parsed (ram : RamBank) (base : ram.base < 2^64) (size : ram.size < 2^64) :
    Runtime.discover (withBank source ram) = some ⟨ram,[0,1]⟩ :=
  discover_withBank (by decide +kernel) (by decide +kernel)
    (by unfold Edit.packed; decide +kernel) (by kernel_rfl) (by kernel_rfl) original base size

def board : MachineConfig := Regression.machineAt 2 (512 * 1024)
regression_board board

-- Reset on hart 0 passes the DTB at 0xffe00000. The supervisor cases
-- use hart 1 and also exercise addresses outside this stub's reach.
def stub : Reset.Args := regression_stub 0 0x7fe00

private def devices : List (Nat × PAddr × Nat × Nat) :=
  [(2,0xffe00000,80249,4610),
   (4,0xffffe000,80247,4617),    -- DTB ends at the split
   (4,0xfffff000,80246,4616),    -- straddles
   (4,0x100000000,80250,4618),   -- starts at the split
   (4,0x13fffe000,80251,4618),   -- longer trailing high range
   (4,0x13ffff000,80250,4618),   -- equal high ranges
   (4,0x17fe00000,80250,4618),   -- longer leading high range
   (8,0x27fe00000,80250,4618),
   (128,0x207fe00000,80250,4618),  -- descriptors before the DTB
   (512,0x100000000,80250,4618)]   -- descriptors after the DTB

example : stub.blob = 0xffe00000 := by decide

-- The symbolic proof and linked-code check are shared by all these instances.
-- The 3 GiB cases are additional applications outside the PC-count regression.
section Boot
private def capacities := [2,3,4,8,128,512]

private theorem resetFits :
    capacities.all (fun gib => Runtime.stubFits machine image (sized gib) 0x200000 stub 2)
      = true := by kernel_rfl

private def directFits (row : Nat × PAddr × Nat × Nat) :=
  Runtime.deviceFits machine image (sized row.1) row.2.1 0x200000 1 2

private theorem allDirect : devices.all directFits = true := by kernel_rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (template : Reloc.Family.Template image source 2) (linked : Runtime.Linked image)
include template linked

theorem resetBoot (gib : Nat) (ok : gib ∈ capacities) :
    ResetSafety (GF := GF) image (sized gib) 0x200000 stub :=
  fromFamilyStub template (template.layout _) linked (List.all_eq_true.mp resetFits _ ok)

theorem directBoot {gib blocks pcs : Nat} {pa : PAddr} (ok : (gib,pa,blocks,pcs) ∈ devices) :
    SupervisorSafety (GF := GF) image (sized gib) pa 0x200000 1 := by
  have fits := List.all_eq_true.mp allDirect (gib,pa,blocks,pcs) ok
  simp only [directFits] at fits
  exact fromFamilyDevice template (template.layout _) linked fits

-- Moving the start of RAM by 1 MiB leaves a 1 MiB firmware reservation.
theorem shifted :
    SupervisorSafety (GF := GF) image (withBank source ⟨0x80100000,3 * 2^30⟩) 0x100000000 0x100000 1 :=
  fromFamilyDevice template (template.layout _) linked (by kernel_rfl)

end Boot

#eval show IO Unit from do
  for gib in [2,4,8,128,512] do
    let out := Runtime.checkStub image (sized gib) 0x200000 stub 200000
    IO.println s!"{gib} GiB, reset -> {out}"
    unless out == some (if gib == 2 then (80249,4610) else (80251,4618)) do
      throw (IO.userError "unexpected reset result")
  for (gib,pa,blocks,pcs) in devices do
    let out := Runtime.checkDevice image (sized gib) pa 0x200000 1 200000
    IO.println s!"{gib} GiB, supervisor DTB at {pa} -> {out}"
    unless out == some (blocks,pcs) do
      throw (IO.userError "unexpected supervisor result")

end M0.PoolChecks
