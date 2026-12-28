import M0.Code.Elf
import MachCSL.Binary.Symbols
import MachCSL.Binary.Text

/-! Generate the small offline input for the M0 certificate declarations.
The linker symbols and the code actually used are rechecked by verify_m0. -/

open MachCSL.Binary

private inductive Selector where
  | exact (name : String)
  | rust (parts : List String)

/-- Rust crate hashes can change on relinking. Require a unique match,
then pin the entire mangled name, index and value in the checked bindings. -/
private def names : List (String × Selector) := [
  ("_start", .exact "_start"),
  ("rootPageTable", .exact "sv48_boot_l4pt"),
  ("bootL3", .exact "sv48_boot_l3pt"),
  ("fallbackL3", .exact "sv39_boot_l3pt"),
  ("bootL2", .exact "bsp_boot_l2pt"),
  ("stackBottom", .exact "boot_stack_bottom"),
  ("stackTop", .exact "boot_stack_top"),
  ("kernelBase", .exact "__kernel_start"),
  ("normalizeRegions", .rust ["20into_non_overlapping"]),
  ("fdtOnce", .rust ["3fdt3FdtE13try_call_once", "riscv_boot"]),
  ("fdtSlow", .rust ["3fdt3FdtE18try_call_once_slow", "riscv_boot"]),
  ("infoOnce", .rust ["13EarlyBootInfoE13try_call_once", "riscv_boot"]),
  ("infoSlow", .rust ["13EarlyBootInfoE18try_call_once_slow", "riscv_boot"]),
  ("bsp_boot_virt", .exact "bsp_boot_virt"),
  ("bsp_zero_bss_loop", .exact "bsp_zero_bss_loop"),
  ("bsp_zero_bss_end", .exact "bsp_zero_bss_end"),
  ("parse_memory_regions", .rust ["4ostd4arch4boot20parse_memory_regions"]),
  ("initramfs", .rust ["4ostd4arch4boot21parse_initramfs_range"]),
  ("riscv_boot", .exact "riscv_boot"),
  ("strAtOffset", .rust ["3Fdt13str_at_offset"]),
  ("reservations", .rust ["3Fdt19memory_reservations"]),
  ("chosen", .rust ["3Fdt6chosen"]),
  ("fdtMemory", .rust ["3Fdt6memory"]),
  ("fromPtr", .rust ["3Fdt8from_ptr"]),
  ("findNode", .rust ["3Fdt9find_node"]),
  ("nodeProperty", .rust ["12NodeProperty5parse"]),
  ("reservationFromBytes", .rust ["17MemoryReservation10from_bytes"]),
  ("cellSizes", .rust ["7FdtNode10cell_sizes"]),
  ("nodeReg", .rust ["7FdtNode3reg"]),
  ("property", .rust ["7FdtNode8property"]),
  ("splitNext", .rust ["13SplitInternalcE4next", "3fdt"]),
  ("skipNode", .rust ["3fdt4node17skip_current_node"]),
  ("nodeFind", .rust ["3fdt4node9find_node"]),
  ("bootargs", .rust ["6Chosen8bootargs"]),
  ("fdtU64", .rust ["7FdtData3u64"]),
  ("memoryRegions", .rust ["6Memory7regions"]),
  ("fromUtf8", .rust ["3str8converts9from_utf8"]),
  ("memchrAligned", .rust ["6memchr14memchr_aligned"]),
  ("memcpyImpl", .rust ["17compiler_builtins3mem6memcpy"]),
  ("memcmp", .exact "memcmp"),
  ("memcpy", .exact "memcpy"),
  ("roStart", .exact "__ex_table_end"),
  ("serialPort", .rust ["4ostd4arch6serial11SERIAL_PORT"]),
  ("hartId", .rust ["4ostd4arch4boot17BOOTSTRAP_HART_ID.0"]),
  ("loadedOffset", .exact "__kernel_loaded_offset"),
  ("cpuLocal", .exact "__cpu_local_start"),
  ("bssStart", .exact "__bss"),
  ("deviceTree", .rust ["4ostd4arch4boot11DEVICE_TREE"]),
  ("earlyInfo", .rust ["4ostd4boot10EARLY_INFO"]),
  ("bssEnd", .exact "__bss_end")]

/-- Each interval is relative to the *owning* linker symbol. Windows
may overlap by two bytes for the final compressed instruction. -/
private def spans : List (String × Nat × Nat) := [
  ("_start", 0x0, 0x110),
  ("normalizeRegions", 0x0, 0x3b6),
  ("fdtOnce", 0x0, 0x2c),
  ("fdtSlow", 0x0, 0x36),
  ("fdtSlow", 0x6a, 0xa0),
  ("infoOnce", 0x0, 0x32),
  ("infoSlow", 0x0, 0x4e),
  ("infoSlow", 0x96, 0x106),
  ("infoSlow", 0x13a, 0x1ac),
  ("bsp_boot_virt", 0x0, 0x30),
  ("parse_memory_regions", 0x0, 0x486),
  ("initramfs", 0x0, 0x74),
  ("initramfs", 0xd0, 0xde),
  ("riscv_boot", 0x0, 0x182),
  ("strAtOffset", 0x0, 0x78),
  ("reservations", 0x0, 0x1e),
  ("chosen", 0x0, 0x68),
  ("fdtMemory", 0x0, 0x48),
  ("fromPtr", 0x0, 0x1f8),
  ("findNode", 0x0, 0x7e),
  ("nodeProperty", 0x0, 0x132),
  ("reservationFromBytes", 0x0, 0x17e),
  ("cellSizes", 0x0, 0x1a8),
  ("nodeReg", 0x0, 0x148),
  ("property", 0x0, 0xf4),
  ("splitNext", 0x0, 0x11c),
  ("skipNode", 0x0, 0x19e),
  ("skipNode", 0x1d4, 0x236),
  ("nodeFind", 0x0, 0x422),
  ("bootargs", 0x0, 0xd6),
  ("fdtU64", 0x0, 0xba),
  ("memoryRegions", 0x0, 0x30),
  ("fromUtf8", 0x0, 0xde),
  ("fromUtf8", 0x156, 0x15e),
  ("fromUtf8", 0x1dc, 0x21e),
  ("memchrAligned", 0x0, 0xc2),
  ("memcpyImpl", 0x0, 0x40),
  ("memcpyImpl", 0x8a, 0xa4),
  ("memcpyImpl", 0x160, 0x182),
  ("memcmp", 0x0, 0x22),
  ("memcpy", 0x0, 0x8)]

/-- Keep later code ranges in a separate generated module. Adding a
function below ostd::init should not invalidate the parser certificates. -/
private def initNames : List (String × Selector) := [
  ("startKernel", .rust ["4ostd4boot12start_kernel"]),
  ("ostdInit", .rust ["4ostd4init"]),
  ("extensionInit", .rust ["4ostd4arch3cpu9extension4init"]),
  ("cpus", .rust ["3Fdt4cpus"]),
  ("nodeString", .rust ["12NodeProperty6as_str"]),
  ("isaSlow", .rust ["13IsaExtensionsE18try_call_once_slow"]),
  ("usableHarts", .rust ["4ostd4arch4boot3smp12usable_harts0"]),
  ("isaNext", .rust ["13SplitInternalcE4next", "4ostd"]),
  ("cstrNew", .rust ["4CStr3new", "3fdt"]),
  ("cstrAsStr", .rust ["4CStr6as_str", "3fdt"]),
  ("cpuProperty", .rust ["3Cpu8property"]),
  ("peekU32", .rust ["7FdtData8peek_u32"]),
  ("logLevel", .rust ["4ostd3log6logger17DYNAMIC_MAX_LEVEL"]),
  ("allocatorInit", .rust ["4ostd2mm5frame9allocator20init_early_allocator"]),
  ("allocator", .rust ["4ostd2mm5frame9allocator15EARLY_ALLOCATOR"]),
  ("commandLine", .exact "__early_cmdline_parser"),
  ("maxLogLevel", .rust ["3log20MAX_LOG_LEVEL_FILTER"]),
  ("logState", .rust ["3log5STATE"]),
  ("logObject", .rust ["3log6LOGGER.0"]),
  ("setLogger", .rust ["3log10set_logger"]),
  ("processorCount", .rust ["4ostd4arch4boot3smp16count_processors"]),
  ("fdtChild", .rust ["_RNCNvMs_", "3fdt4node", "7FdtNode8children0", "4ostd"]),
  ("nodeUsize", .rust ["3fdt4node", "12NodeProperty8as_usize"]),
  ("cpuLocalEnd", .exact "__cpu_local_end"),
  ("earlyAlloc", .rust ["4ostd2mm5frame9allocator11early_alloc"]),
  ("copyBsp", .rust ["_RNvNtNt", "4ostd3cpu5local15copy_bsp_for_ap"]),
  ("currentCpu", .rust ["4ostd3cpu2id7current11CURRENT_CPU"]),
  ("numCpus", .rust ["4ostd3cpu2id8NUM_CPUS"]),
  ("writeLog", .rust ["4ostd3log6logger18___write_log_record"]),
  ("fmtWrite", .rust ["4core3fmt5write"]),
  ("frameMeta", .rust ["4ostd2mm5frame4meta4init"]),
  ("isaExtensions", .rust ["4ostd4arch3cpu9extension21GLOBAL_ISA_EXTENSIONS"])]

private def initSpans : List (String × Nat × Nat) := [
  ("riscv_boot", 0x182, 0x18a),
  ("startKernel", 0, 0xc),
  ("ostdInit", 0, 0xf6),
  ("commandLine", 0, 8),
  ("setLogger", 0, 0x38),
  ("processorCount", 0, 0x254),
  ("fdtChild", 0, 0x136),
  ("nodeUsize", 0, 0x56),
  ("copyBsp", 0, 0x5a),
  ("copyBsp", 0xf8, 0x112),
  ("allocatorInit", 0, 0x256),
  ("writeLog", 0, 0xe4),
  ("frameMeta", 0, 0x146),
  ("frameMeta", 0x3f4, 0x4be),
  ("extensionInit", 0, 0x7c8),
  ("cpus", 0, 0x152),
  ("nodeString", 0, 0x3e),
  ("isaSlow", 0, 0x36),
  ("isaSlow", 0x6e, 0x84),
  ("usableHarts", 0, 0xea),
  ("isaNext", 0, 0x11c),
  ("cstrNew", 0, 0x1c),
  ("cstrAsStr", 0, 0x24),
  ("cpuProperty", 0, 0xfe),
  ("peekU32", 0, 0x36),
  ("memchrAligned", 0xc0, 0xca)]

private def readName (t : Symbols) (i : Nat) : Option String := do
  let atStr := readLE t.file.byte (t.start + 24 * i) 4
  guard (atStr < t.length)
  let mut bs := ByteArray.empty
  for j in [atStr:t.length] do
    let c := t.file.byte (t.strings + j)
    if c == 0 then return (← String.fromUTF8? bs)
    bs := bs.push c.toUInt8
  none

private def matchesName (s : Selector) (n : String) : Bool :=
  match s with
  | .exact key => key == n
  | .rust parts => n.startsWith "_R" && parts.all fun part => n.contains part

private def resolveAll (t : Symbols) (keys : List (String × Selector)) : IO (List (String × Binding)) := do
  let mut found := []
  for i in [:t.size] do
    let some n := readName t i | continue
    for (id, sel) in keys do
      unless matchesName sel n do continue
      let some a := t.at? i n | continue
      if (found.lookup id).isSome then throw (IO.userError s!"ambiguous symbol {id}")
      found := (id, (⟨n, i, a⟩ : Binding)) :: found
  return ← keys.mapM fun (id, _) => do
    let some b := found.lookup id | throw (IO.userError s!"missing linker symbol {id}")
    return (id, b)

private def hex (n : Nat) : String := "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower

private def generate (img : Image) (bindings : List (String × Binding))
    (keys : List (String × Selector)) (ranges : List (String × Nat × Nat))
    (bindingName snapshotName : String) : IO String := do
  let mut decls := ""
  let mut checks := #[]
  for (id, _) in keys do
    let some ⟨name, i, a⟩ := bindings.lookup id | throw (IO.userError s!"unknown symbol {id}")
    decls := decls ++ s!"def {id} : BitVec 64 := {hex a.toNat}\n"
    checks := checks.push s!"⟨{reprStr name}, {i}, {id}⟩"
  let mut parts := #[]
  for (id, start, stop) in ranges do
    let some sym := bindings.lookup id | throw (IO.userError s!"unknown symbol {id}")
    let lo := sym.addr.toNat + start
    let hi := sym.addr.toNat + stop
    let some pa := img.physical? lo | throw (IO.userError s!"no executable bytes at {hex lo}")
    unless hi ≥ lo + 4 && img.physical? (hi-4) == some (pa + (hi-lo) - 4) do
      throw (IO.userError s!"incomplete executable range at {hex lo}")
    -- Check the entire interval, including gaps between fetch windows.
    unless img.segments.any (fun s => s.flags &&& 1 == 1 && s.va ≤ lo && hi ≤ s.va + s.filesz) do
      throw (IO.userError s!"span crosses a segment at {hex lo}")
    let mut v := 0
    for j in [:hi-lo] do
      v := (v <<< 8) + (img.boot.byte (pa + (hi-lo) - j - 1)).toNat
    parts := parts.push s!"⟨{hex lo}, {hi-lo}, {hex v}⟩"
  return "import MachCSL.Tactic.Code\nimport MachCSL.Binary.Symbols\n\n" ++
    "/-! Generated by tools/m0_snapshot.lean. The actual ELF is checked separately. -/\n\n" ++
    "namespace M0.KA\n\n" ++ decls ++ "\ndef " ++ bindingName ++ " : List MachCSL.Binary.Binding :=\n  [" ++
    String.intercalate ",\n   " checks.toList ++ "]\n\n" ++
    "def " ++ snapshotName ++ " : MachCSL.Binary.Snapshot :=\n  [" ++
    String.intercalate ",\n   " parts.toList ++ "]\n\nend M0.KA\n"

private def outputFile (args : List String) (dst output : String) : IO Unit := do
  match args with
  | ["--emit"] =>
    if ← System.FilePath.pathExists dst then
      if (← IO.FS.readFile dst).replace "\r\n" "\n" == output then return
    IO.FS.writeFile dst output
  | ["--check"] =>
    unless (← IO.FS.readFile dst).replace "\r\n" "\n" == output do
      throw (IO.userError s!"{dst} differs from the linked ELF")
  | _ => throw (IO.userError "expected --check or --emit")

def main (args : List String) : IO Unit := do
  let input := File.pack (← IO.FS.readBinFile ".lake/m0/m0.elf")
  let some img := M0.File.load input | throw (IO.userError "invalid M0 ELF")
  let some syms := img.file.symbols? | throw (IO.userError "invalid or missing .symtab")
  let keys := names ++ initNames
  let ids := keys.map Prod.fst
  unless ids.eraseDups.length == ids.length do
    throw (IO.userError "duplicate snapshot binding identifier")
  let bindings ← resolveAll syms keys
  let boot ← generate img bindings names spans "bindings" "snapshot"
  let kernel ← generate img bindings initNames initSpans "initBindings" "initSnapshot"
  outputFile args "M0/Code/Image.lean" boot
  outputFile args "M0/Code/InitImage.lean" kernel
  IO.println s!"Checked {keys.length} ELF symbols and {spans.length + initSpans.length} code ranges."
