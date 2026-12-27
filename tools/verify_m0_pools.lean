import M0.Runtime.Reloc.Family
import MachCSL.Binary.Embed

/-! Optional replay on one ELF and five synthetic two-hart DTBs.
The kernel checks the discovered resources and launch conditions.
The executable regression separately checks block and distinct PC counts. -/

namespace M0.PoolChecks
open MachCSL M0.Runtime

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)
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

def board : MachineConfig := ⟨2,⟨0x80000000,512 * 2^30⟩⟩
local instance : Board := ⟨board,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩

-- Reset on hart 0 passes the DTB at 0xffe00000. The supervisor cases
-- use hart 1 and also exercise addresses outside this stub's reach.
def stub : Reset.Args :=
  ⟨0,0x7fe00,Bare.base 0x00000513 (.addi 10 0 0),Bare.base 0x7fe00597 (.auipc 11 0x7fe00),
    rfl,rfl,rfl,rfl⟩

private def devices : List (Nat × PAddr × Nat × Nat) :=
  [(2,0xffe00000,80243,4569),
   (4,0xffffe000,80241,4576),    -- DTB ends at the split
   (4,0xfffff000,80240,4575),    -- straddles
   (4,0x100000000,80244,4577),   -- starts at the split
   (4,0x13fffe000,80245,4577),   -- longer trailing high range
   (4,0x13ffff000,80244,4577),   -- equal high ranges
   (4,0x17fe00000,80244,4577),   -- longer leading high range
   (8,0x27fe00000,80244,4577),
   (128,0x207fe00000,80244,4577),  -- descriptors before the DTB
   (512,0x100000000,80244,4577)]   -- descriptors after the DTB

example : stub.blob = 0xffe00000 := by decide

-- The symbolic proof and linked-code check are shared by all these instances.
-- The 3 GiB cases are additional applications outside the PC-count regression.
section Boot
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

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
    ∃ (s : Selection machine (sized gib) stub.blob 0x200000 stub.hid.toNat) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.bootTo s.index stub image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  fromFamilyStub template (template.layout _) linked (List.all_eq_true.mp resetFits _ ok)

theorem directBoot {gib blocks pcs : Nat} {pa : PAddr} (ok : (gib,pa,blocks,pcs) ∈ devices) :
    ∃ (s : Selection machine (sized gib) pa 0x200000 1) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap := by
  have fits := List.all_eq_true.mp allDirect (gib,pa,blocks,pcs) ok
  simp only [directFits] at fits
  exact fromFamilyDevice template (template.layout _) linked fits

-- Moving the start of RAM by 1 MiB leaves a 1 MiB firmware reservation.
theorem shifted :
    ∃ (s : Selection machine (withBank source ⟨0x80100000,3 * 2^30⟩) 0x100000000 0x100000 1)
      (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  fromFamilyDevice template (template.layout _) linked (by kernel_rfl)

end Boot

#eval show IO Unit from do
  for gib in [2,4,8,128,512] do
    let out := Runtime.checkStub image (sized gib) 0x200000 stub 200000
    IO.println s!"{gib} GiB, reset -> {out}"
    unless out == some (if gib == 2 then (80243,4569) else (80245,4577)) do
      throw (IO.userError "unexpected reset result")
  for (gib,pa,blocks,pcs) in devices do
    let out := Runtime.checkDevice image (sized gib) pa 0x200000 1 200000
    IO.println s!"{gib} GiB, supervisor DTB at {pa} -> {out}"
    unless out == some (blocks,pcs) do
      throw (IO.userError "unexpected supervisor result")

end M0.PoolChecks
