import M0.Code.Elf
import MachCSL.Binary.Symbols
import MachCSL.Binary.Text

/-! Generate the small offline input for the M0 certificate declarations.
The linker symbols and the code actually used are rechecked by verify_m0. -/

open MachCSL.Binary

private inductive Selector where
  | exact (name : String)
  | rust (parts : List String)
  | switchTable (parts : List String)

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
  ("isaExtensions", .rust ["4ostd4arch3cpu9extension21GLOBAL_ISA_EXTENSIONS"]),
  ("cmdSlow", .rust ["12EarlyCmdlineE18try_call_once_slow"]),
  ("cmdOnce", .rust ["13early_cmdline13EARLY_CMDLINE"]),
  ("apOnce", .rust ["15copy_bsp_for_ap0", "18try_call_once_slow"]),
  ("memset", .exact "memset"),
  ("frameAllocatorInit", .rust ["4ostd2mm5frame9allocator4init"]),
  ("addFreeMemory", .rust ["20GlobalFrameAllocator15add_free_memory"]),
  ("frameAlloc", .rust ["20GlobalFrameAllocator5alloc"]),
  ("currentRacy", .rust ["5CpuId12current_racy"]),
  ("getSlot", .rust ["4ostd2mm5frame4meta8get_slot"]),
  ("fmtRange", .rust ["5RangejENtNtB8_3fmt5Debug3fmt", "4ostd"]),
  ("insertChunk", .rust ["20osdk_frame_allocator3set", "8BuddySetKj20_E12insert_chunk"]),
  ("poolAlloc", .rust ["20osdk_frame_allocator5pools5alloc"]),
  ("initKernelTable", .rust ["4ostd2mm6kspace22init_kernel_page_table"]),
  ("newKernelTable", .rust ["6kspace14KernelPtConfigE21new_kernel_page_table"]),
  ("frameAllocatorRef", .exact "__GLOBAL_FRAME_ALLOCATOR_REF"),
  ("apHartId", .rust ["18AP_CURRENT_HART_ID"]),
  ("flushOps", .rust ["4ostd2mm3tlb9FLUSH_OPS"]),
  ("frameCache", .rust ["20osdk_frame_allocator5cache5CACHE"]),
  ("freeCounter", .rust ["20osdk_frame_allocator31___LOCAL_COUNTER_TOTAL_FREE_SIZE"]),
  ("fmtLevel", .rust ["4ostd3log5level", "5Level", "7Display3fmt"]),
  ("fmtName", .rust ["4core3fmtReNtB6_7Display3fmt", "4ostd"]),
  ("fmtArgs", .rust ["4core3fmtRNtB6_9Arguments", "7Display3fmt", "4ostd"]),
  ("globalPool", .rust ["20osdk_frame_allocator5pools11GLOBAL_POOL"]),
  ("globalPoolSize", .rust ["20osdk_frame_allocator5pools16GLOBAL_POOL_SIZE"]),
  ("bootBorrow", .rust ["7boot_pt11with_borrow", "5frame4meta4init"]),
  ("bootDfs", .rust ["7boot_pt17dfs_walk_on_leave", "15from_current_pt"]),
  ("pteFromRepr", .rust ["14PageTableEntry", "8PteTrait9from_repr"]),
  ("bootTable", .rust ["7boot_pt15BOOT_PAGE_TABLE"]),
  ("bootDismissed", .rust ["7boot_pt12IS_DISMISSED"]),
  ("preemptInfo", .rust ["9cpu_local12PREEMPT_INFO"]),
  ("incGuard", .rust ["9cpu_local15inc_guard_count"]),
  ("decGuard", .rust ["9cpu_local15dec_guard_count"]),
  ("maxPaddr", .rust ["4ostd2mm5frame9MAX_PADDR"]),
  ("minPaddr", .rust ["4ostd2mm5frame9MIN_PADDR"]),
  ("listId", .rust ["17LIST_ID_ALLOCATOR"]),
  ("unwrapFailed", .rust ["4core6option13unwrap_failed"]),
  ("segmentKernel", .rust ["10KernelMetaE11from_unused", "20mark_unusable_ranges"]),
  ("segmentPage", .rust ["12MetaPageMetaE11from_unused"]),
  ("segmentReserved", .rust ["18ReservedMemoryMetaE11from_unused", "20mark_unusable_rangess1_0"]),
  ("segmentUnusable", .rust ["18UnusableMemoryMetaE11from_unused", "20mark_unusable_rangess0_0"]),
  ("segmentEarly", .rust ["23EarlyAllocatedFrameMetaE11from_unused"]),
  ("writeStr", .rust ["9SbiSerial", "5Write9write_str"])]

private def initSpans : List (String × Nat × Nat) := [
  ("riscv_boot", 0x182, 0x18a),
  ("startKernel", 0, 0xc),
  ("ostdInit", 0, 0xe6),
  ("ostdInit", 0x19a, 0x1ae),
  ("cmdSlow", 0, 0x8e),
  ("commandLine", 0, 0xa),
  ("setLogger", 0, 0x38),
  ("processorCount", 0, 0x254),
  ("fdtChild", 0, 0x136),
  ("nodeUsize", 0, 0x56),
  ("copyBsp", 0, 0x5a),
  ("copyBsp", 0xfa, 0x114),
  ("allocatorInit", 0, 0x256),
  ("writeLog", 0, 0xe4),
  ("frameMeta", 0, 0x146),
  ("frameMeta", 0x3f2, 0x4bc),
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

/- Additional verified callers live in separate snapshots so changes to their
   internal ranges do not invalidate the boot parser. -/
private def metadataSpans : List (String × Nat × Nat) :=
  [("frameMeta", 0x1ac, 0x27e),
   ("frameMeta", 0x2a6, 0x2f8),
   ("frameMeta", 0x366, 0x3f4),
   ("frameMeta", 0x4ba, 0x4d4),
   ("frameMeta", 0x4f6, 0x528),
   ("frameMeta", 0x542, 0x54c),
   ("frameMeta", 0x55c, 0x572),
   ("frameMeta", 0x580, 0x59c),
   ("frameMeta", 0x5d4, 0x60c),
   ("frameMeta", 0x64a, 0x682),
   ("bootBorrow", 0x0, 0xe2),
   ("bootBorrow", 0x10a, 0x1e2),
   ("bootBorrow", 0x24e, 0x31a),
   ("bootBorrow", 0x386, 0x3fc),
   ("bootBorrow", 0x468, 0x52c),
   ("bootBorrow", 0x546, 0x594),
   ("bootDfs", 0x0, 0xa6),
   ("pteFromRepr", 0x0, 0xc8),
   ("pteFromRepr", 0xfc, 0x11e),
   ("incGuard", 0x0, 0x28),
   ("decGuard", 0x0, 0x28),
   ("segmentEarly", 0x0, 0x142),
   ("segmentEarly", 0x156, 0x168),
   ("segmentKernel", 0x28, 0x30),
   ("segmentKernel", 0x70, 0x82),
   ("segmentKernel", 0xa6, 0xb0),
   ("segmentKernel", 0xf8, 0x108),
   ("segmentPage", 0x28, 0x30),
   ("segmentPage", 0x70, 0x82),
   ("segmentPage", 0xa6, 0xb0),
   ("segmentPage", 0xf8, 0x108),
   ("segmentReserved", 0x28, 0x30),
   ("segmentReserved", 0x70, 0x82),
   ("segmentReserved", 0xa6, 0xb0),
   ("segmentReserved", 0xf8, 0x108),
   ("segmentUnusable", 0x28, 0x30),
   ("segmentUnusable", 0x70, 0x82),
   ("segmentUnusable", 0xa6, 0xb0),
   ("segmentUnusable", 0xf8, 0x108)]

private def allocatorSpans : List (String × Nat × Nat) := [
  ("ostdInit", 0xe6, 0x100),
  ("frameAllocatorInit", 0x0, 0x46),
  ("frameAllocatorInit", 0x50, 0x158),
  ("frameAllocatorInit", 0x160, 0x210),
  ("frameAllocatorInit", 0x224, 0x24e),
  ("frameAllocatorInit", 0x252, 0x358),
  ("currentRacy", 0x0, 0x24),
  ("addFreeMemory", 0x0, 0x42),
  ("addFreeMemory", 0x7c, 0x1d4),
  ("addFreeMemory", 0x1d8, 0x1de),
  ("addFreeMemory", 0x1e2, 0x216),
  ("getSlot", 0x0, 0x4c),
  ("insertChunk", 0x0, 0xc8),
  ("insertChunk", 0x120, 0x1a6),
  ("insertChunk", 0x276, 0x28c),
  ("initKernelTable", 0x0, 0x7c),
  ("newKernelTable", 0x0, 0x2a),
  ("frameAlloc", 0x0, 0x18),
  ("frameAlloc", 0x1c, 0x22),
  ("frameAlloc", 0x36, 0x6a),
  ("frameAlloc", 0xd2, 0xda),
  ("frameAlloc", 0x1ee, 0x1fc)]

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
    | .switchTable parts => n.startsWith ".Lswitch.table._R" && parts.all fun part => n.contains part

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

private def blockNames : List (String × Selector) :=
  [("cpuLocalStorages", .rust ["4ostd3cpu5local18CPU_LOCAL_STORAGES"]),
   ("fdtU32", .rust ["7FdtData3u32"])]

private def spillSpans : List (String × Nat × Nat) :=
  [("copyBsp", 0x112, 0x122), ("copyBsp", 0x17a, 0x18a)]

private def formatNames : List (String × Selector) :=
  [("fmtNames", .switchTable ["4ostd3log5level", "7Display3fmt"]),
   ("fmtPad", .rust ["4core3fmt", "9Formatter3pad"]),
   ("fmtStrDisplay", .rust ["4core3fmteNtB5_7Display3fmt"]),
   ("fmtArgsDisplay", .rust ["4core3fmtNtB5_9ArgumentsNtB5_7Display3fmt"]),
   ("fmtIntegral", .rust ["4core3fmtNtB5_9Formatter12pad_integral"]),
   ("fmtPrefix", .rust ["4core3fmt", "9Formatter12pad_integral12write_prefix"]),
   ("fmtLowerHex", .rust ["4core3fmt3numjNtB7_8LowerHex3fmt"])]

private def formatSpans : List (String × Nat × Nat) :=
  [("fmtWrite", 0, 0xc8), ("fmtWrite", 0x110, 0x15e), ("fmtWrite", 0x16e, 0x1b6),
   ("fmtLevel", 0, 0x2e), ("fmtPad", 0, 0x2a), ("fmtPad", 0xda, 0x100),
   ("writeStr", 0, 0x28), ("fmtArgs", 0, 0xa), ("fmtName", 0, 0x14),
   ("fmtArgsDisplay", 0, 0x12), ("fmtStrDisplay", 0, 0x10),
   ("fmtRange", 0, 0x16), ("fmtRange", 0x2a, 0x38), ("fmtRange", 0x44, 0x5a),
   ("fmtRange", 0x64, 0x72), ("fmtRange", 0x8a, 0x9c), ("fmtLowerHex", 0, 0x52),
   ("fmtIntegral", 0, 0x46), ("fmtIntegral", 0xc0, 0xe8), ("fmtIntegral", 0x188, 0x1b2),
   ("fmtPrefix", 0, 0x1a), ("fmtPrefix", 0x2a, 0x2e), ("fmtPrefix", 0x44, 0x56),
   ("writeLog", 0xe4, 0xf2), ("writeLog", 0xf6, 0x102)]

private def generate (img : Image) (bindings : List (String × Binding))
    (keys : List (String × Selector)) (ranges : List (String × Nat × Nat))
    (bindingName snapshotName : String) (ns := "M0.KA")
    (pointers : List (String × String × Nat) := []) : IO String := do
  let mut decls := ""
  let mut checks := #[]
  for (id, _) in keys do
    let some ⟨name, i, a⟩ := bindings.lookup id | throw (IO.userError s!"unknown symbol {id}")
    decls := decls ++ s!"def {id} : BitVec 64 := {hex a.toNat}\n"
    checks := checks.push s!"⟨{reprStr name}, {i}, {id}⟩"
  -- Indirect data pointers are hints. The load proof rechecks the slot and its
  -- contents in the original image, even if the generator resolves it incorrectly.
  for (id, table, index) in pointers do
    let some b := bindings.lookup table | throw (IO.userError s!"unknown table {table}")
    let va := b.addr.toNat + 8 * index
    let some seg := img.segments.find? (fun s => s.va ≤ va && va + 8 ≤ s.va + s.filesz)
      | throw (IO.userError s!"missing {table}[{index}] in the ELF")
    let ptr := readLE img.file.byte (seg.offset + (va - seg.va)) 8
    decls := decls ++ s!"def {id} : BitVec 64 := {hex ptr}\n"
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
  let imports := if ranges.isEmpty then "import MachCSL.Binary.Symbols\n\n"
    else if keys.isEmpty then "import M0.Code.InitImage\n\n"
    else "import MachCSL.Tactic.Code\nimport MachCSL.Binary.Symbols\n\n"
  let header := if keys.isEmpty then "" else
    decls ++ "\ndef " ++ bindingName ++ " : List MachCSL.Binary.Binding :=\n  [" ++
    String.intercalate ",\n   " checks.toList ++ "]\n\n"
  return imports ++
    "/-! Generated by tools/m0_snapshot.lean. The actual ELF is checked separately. -/\n\n" ++
    "namespace " ++ ns ++ "\n\n" ++ header ++
    (if ranges.isEmpty then "" else "def " ++ snapshotName ++ " : MachCSL.Binary.Snapshot :=\n  [" ++
    String.intercalate ",\n   " parts.toList ++ "]\n\n") ++ "end " ++ ns ++ "\n"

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
  let keys := names ++ initNames ++ blockNames ++ formatNames
  let ids := keys.map Prod.fst
  unless ids.eraseDups.length == ids.length do
    throw (IO.userError "duplicate snapshot binding identifier")
  let bindings ← resolveAll syms keys
  let boot ← generate img bindings names spans "bindings" "snapshot"
  let kernel ← generate img bindings initNames initSpans "initBindings" "initSnapshot"
  outputFile args "M0/Code/Image.lean" boot
  outputFile args "M0/Code/InitImage.lean" kernel
  let formatImage ← generate img bindings formatNames formatSpans "formatBindings" "formatSnapshot"
    (pointers := [("fmtInfoText", "fmtNames", 6)])
  outputFile args "M0/Code/FormatImage.lean" formatImage
  let blocks ← generate img bindings blockNames [] "extraBindings" "" "M0.Runtime.Blocks"
  outputFile args "M0/Code/Blocks/Bindings.lean" blocks
  for (name, file, ranges) in [("spill", "Spill", spillSpans), ("metadata", "Metadata", metadataSpans), ("allocator", "Allocator", allocatorSpans)] do
    let snap ← generate img bindings [] ranges "" (name ++ "Snapshot")
    outputFile args ("M0/Code/" ++ file ++ "Image.lean") snap
  let count := spans.length + initSpans.length + metadataSpans.length + allocatorSpans.length + spillSpans.length + formatSpans.length
  IO.println s!"Checked {keys.length} ELF symbols and {count} code ranges."
