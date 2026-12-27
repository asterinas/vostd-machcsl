import M0.Runtime.Reloc.Launch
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

-- The memory node's 64-bit big-endian size is in the first little-endian chunk.
example : (List.range 8).map (fun i => source.byte (552 + i)) = [0,0,0,0,4,0,0,0] := by
  decide +kernel

private def sized (gib : Nat) : File :=
  let n := gib * 2^30
  let encoded := ((List.range 8).map fun i =>
    ((n >>> (8 * (7 - i))) % 256) <<< (8 * (552 + i))).sum
  let chunk := source.chunks.headD 0 - (4 <<< (8*556)) + encoded
  {source with chunks := chunk :: source.chunks.tail}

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
example : [2,4,8,128,512].all (fun gib =>
    decide (Runtime.discover (sized gib) = some ⟨⟨0x80000000,gib * 2^30⟩,[0,1]⟩) &&
    Runtime.stubFits machine image (sized gib) 0x200000 stub 2) = true := by kernel_rfl
example : devices.all (fun (gib,pa,_,_) =>
    Runtime.deviceFits machine image (sized gib) pa 0x200000 1 2) = true := by kernel_rfl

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
