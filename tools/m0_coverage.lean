import M0.Memory.FrameMeta

/-! Export the rows of the continuous reset proof, grouped by the
first phase needing each PC. This report uses the checked-in snapshots.
Run tools/verify_m0.lean separately to check the local ELF and DTB. -/
open M0

namespace M0.Coverage

def phases : List (String × Switch.Code) :=
  [("Bare", (barePCs Bare.entryPC Bare.prefixRows).zip Bare.prefixRows),
   ("Switch", Switch.rows ++ [(highPC, highRow)]),
   ("Bss", Bss.rows),
   ("Rust.entry", Rust.entryRows),
   ("Sbi", Sbi.rows),
   ("Rust.after", Rust.afterRows),
   ("Rust.Fdt", Rust.Fdt.rows),
   ("Rust.PostFdt", Rust.PostFdt.rows),
   ("Early.chosen", Early.chosenRows),
   ("Args", Args.extraRows),
   ("Regions", Regions.rows),
   ("Regions.init", Regions.initRows),
   ("Regions.Search", Regions.Search.extraRows),
   ("Regions.Dram", Regions.Dram.rows),
   ("Regions.Reserved", Regions.Reserved.extraRows),
   ("Regions.Collect", Regions.Collect.extraRows),
   ("Regions.Normalize", Regions.Normalize.extraRows),
   ("Publish", Publish.extraRows),
   ("KernelInit.calls", KernelInit.rows KernelInit.linked),
   ("KernelInit.Cpus", KernelInit.Cpus.extraRows),
   ("KernelInit.Isa", KernelInit.Isa.extraRows),
   ("Extensions", Extensions.extraRows),
   ("Allocator", Allocator.extraRows),
   ("Logger", Logger.extraRows),
   ("Processors", Processors.traversal),
   ("Processors.Bsp", Processors.Bsp.rows),
   ("CpuLocal", CpuLocal.extraRows),
   ("CpuLocal.publish", CpuLocal.publishRows),
   ("FrameMeta", FrameMeta.scanRows),
   ("FrameMeta.log", FrameMeta.logRows)]

private def hex (n : Nat) : String := "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower

/-- The range index and byte offset stay useful across a relink when
the order and extent of the generated snapshot ranges are unchanged. -/
private def source (pc word : Nat) : IO String := do
  for (name, ranges) in [("Image", KA.snapshot), ("InitImage", KA.initSnapshot)] do
    for (span, index) in ranges.zipIdx do
      if span.start ≤ pc && pc + 4 ≤ span.start + span.size then
        unless MachCSL.Binary.lookup [span] pc == some word do
          throw (IO.userError s!"snapshot word mismatch at {hex pc}")
        return s!"{name}\t{index}\t{hex span.start}\t{hex (pc - span.start)}"
  throw (IO.userError s!"missing snapshot range at {hex pc}")

def report : IO String := do
  let listed := phases.flatMap fun (_, rows) => rows.map Prod.fst
  unless listed == formatPCs do
    throw (IO.userError "phase list differs from the reset coverage theorem")
  let mut out := #["phase\tpc\tphysical_address\twidth\tfetch_word_le\tsnapshot\trange_index\trange_start\trange_offset\n"]
  for (name,rows) in phases do
    for (pc,row) in rows do
      let pa := if pc.toNat < 0xffffffff00000000 then pc else KA.highPA pc
      let width := if row.rvc then 2 else 4
      let location ← source pc.toNat row.word.toNat
      out := out.push s!"{name}\t{hex pc.toNat}\t{hex pa.toNat}\t{width}\t{hex row.word.toNat}\t{location}\n"
  return String.join out.toList

end M0.Coverage

def main : IO Unit := do
  let path := ".lake/m0/verified-pcs.tsv"
  let text ← Coverage.report
  IO.FS.createDirAll ".lake/m0"
  IO.FS.writeFile path text
  IO.println s!"Wrote {formatPCs.length} distinct kernel PCs to {path}."
