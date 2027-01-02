import M0.Code.Elf
import M0.Code.Instruction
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

/-- Inclusive instruction indices. A fetch always needs four bytes, even
for a compressed instruction. Some snapshots also supply a trailing halfword
to an adjacent code range. Neither endpoint is a byte displacement. -/
private structure Window where
  id : String
  first : Nat
  last : Nat
  extra : Nat

private def window (id : String) (first last : Nat) : Window := ⟨id, first, last, 0⟩
private def padded (id : String) (first last : Nat) : Window := ⟨id, first, last, 2⟩

private def spans : List Window := [
  window "_start" 0 76,
  window "normalizeRegions" 0 318,
  window "fdtOnce" 0 15,
  window "fdtSlow" 0 14,
  window "fdtSlow" 31 50,
  window "infoOnce" 0 18,
  window "infoSlow" 0 28,
  window "infoSlow" 49 82,
  window "infoSlow" 99 138,
  window "bsp_boot_virt" 0 12,
  window "parse_memory_regions" 0 387,
  window "initramfs" 0 42,
  window "initramfs" 82 87,
  window "riscv_boot" 0 122,
  window "strAtOffset" 0 39,
  window "reservations" 0 10,
  window "chosen" 0 41,
  window "fdtMemory" 0 29,
  window "fromPtr" 0 151,
  window "findNode" 0 50,
  window "nodeProperty" 0 95,
  window "reservationFromBytes" 0 117,
  window "cellSizes" 0 158,
  window "nodeReg" 0 123,
  window "property" 0 96,
  window "splitNext" 0 100,
  window "skipNode" 0 142,
  window "skipNode" 162 195,
  window "nodeFind" 0 384,
  window "bootargs" 0 85,
  window "fdtU64" 0 58,
  window "memoryRegions" 0 20,
  window "fromUtf8" 0 68,
  window "fromUtf8" 104 105,
  window "fromUtf8" 140 169,
  window "memchrAligned" 0 56,
  window "memcpyImpl" 0 21,
  window "memcpyImpl" 44 51,
  window "memcpyImpl" 106 117,
  window "memcmp" 0 11,
  window "memcpy" 0 1]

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

private def initSpans : List Window := [
  window "riscv_boot" 123 124,
  window "startKernel" 0 3,
  window "ostdInit" 0 68,
  window "ostdInit" 123 127,
  window "cmdSlow" 0 42,
  window "commandLine" 0 2,
  window "setLogger" 0 17,
  padded "processorCount" 0 192,
  window "fdtChild" 0 115,
  window "nodeUsize" 0 29,
  window "copyBsp" 0 32,
  window "copyBsp" 84 95,
  padded "allocatorInit" 0 206,
  window "writeLog" 0 74,
  window "frameMeta" 0 107,
  window "frameMeta" 354 419,
  window "extensionInit" 0 673,
  padded "cpus" 0 121,
  padded "nodeString" 0 24,
  window "isaSlow" 0 14,
  window "isaSlow" 31 38,
  window "usableHarts" 0 83,
  window "isaNext" 0 100,
  window "cstrNew" 0 9,
  window "cstrAsStr" 0 14,
  window "cpuProperty" 0 100,
  window "peekU32" 0 18,
  window "memchrAligned" 57 59]

/- Additional verified callers live in separate snapshots so changes to their
   internal ranges do not invalidate the boot parser. -/
private def metadataSpans : List Window :=
  [padded "frameMeta" 138 213,
   window "frameMeta" 230 258,
   window "frameMeta" 302 353,
   window "frameMeta" 420 429,
   window "frameMeta" 439 455,
   window "frameMeta" 465 467,
   window "frameMeta" 474 479,
   window "frameMeta" 485 492,
   window "frameMeta" 512 528,
   window "frameMeta" 546 569,
   window "bootBorrow" 0 80,
   window "bootBorrow" 95 168,
   window "bootBorrow" 206 269,
   window "bootBorrow" 307 343,
   padded "bootBorrow" 381 443,
   window "bootBorrow" 451 478,
   window "bootDfs" 0 58,
   padded "pteFromRepr" 0 64,
   window "pteFromRepr" 82 95,
   window "incGuard" 0 13,
   window "decGuard" 0 13,
   window "segmentEarly" 0 109,
   window "segmentEarly" 118 122,
   window "segmentKernel" 19 20,
   window "segmentKernel" 48 52,
   window "segmentKernel" 63 65,
   window "segmentKernel" 88 92,
   window "segmentPage" 19 20,
   window "segmentPage" 48 52,
   window "segmentPage" 63 65,
   window "segmentPage" 88 92,
   window "segmentReserved" 19 20,
   window "segmentReserved" 48 52,
   window "segmentReserved" 63 65,
   window "segmentReserved" 88 92,
   window "segmentUnusable" 19 20,
   window "segmentUnusable" 48 52,
   window "segmentUnusable" 63 65,
   window "segmentUnusable" 88 92]

private def allocatorSpans : List Window := [
  padded "ostdInit" 69 76,
  window "frameAllocatorInit" 0 20,
  padded "frameAllocatorInit" 25 117,
  padded "frameAllocatorInit" 122 184,
  window "frameAllocatorInit" 194 211,
  window "frameAllocatorInit" 215 305,
  window "currentRacy" 0 11,
  window "addFreeMemory" 0 24,
  window "addFreeMemory" 44 152,
  padded "addFreeMemory" 155 155,
  window "addFreeMemory" 158 178,
  window "getSlot" 0 24,
  padded "insertChunk" 0 70,
  window "insertChunk" 103 160,
  window "insertChunk" 234 239,
  window "initKernelTable" 0 43,
  window "newKernelTable" 0 17,
  window "frameAlloc" 0 9,
  window "frameAlloc" 12 13,
  window "frameAlloc" 21 36,
  window "frameAlloc" 72 73,
  window "frameAlloc" 171 175]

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

private def poolNames : List (String × Selector) :=
  [("localPool", .rust ["20osdk_frame_allocator5pools10LOCAL_POOL"]),
   ("localAllocChunk", .rust ["20osdk_frame_allocator3set", "8BuddySetKj12_E11alloc_chunk"])]

private def poolSpans : List Window :=
  [window "poolAlloc" 0 74, window "poolAlloc" 116 118, window "poolAlloc" 120 128]

private def poolMissSpans : List Window :=
  [window "localAllocChunk" 0 15, window "localAllocChunk" 141 175, window "poolAlloc" 129 130]

private def poolGlobalNames : List (String × Selector) :=
  [("globalAllocChunk", .rust ["20osdk_frame_allocator3set", "8BuddySetKj20_E11alloc_chunk"])]

private def poolGlobalSpans : List Window :=
  [window "poolAlloc" 145 147, window "poolAlloc" 150 154, window "poolAlloc" 159 165,
   window "globalAllocChunk" 0 15, window "globalAllocChunk" 141 178]

private def poolRemoveSpans : List Window :=
  [window "globalAllocChunk" 21 52]

private def poolLocalTakeSpans : List Window := [window "localAllocChunk" 21 140]

private def poolLocalSuccessSpans : List Window := [window "poolAlloc" 131 136, window "poolAlloc" 144 144]

private def poolSelectSpans : List Window := [window "localAllocChunk" 176 178]

private def poolZeroSpans : List Window := [window "globalAllocChunk" 16 20]

private def poolHitSpans : List Window := [window "frameAlloc" 74 81]

private def poolCacheSpans : List Window :=
  [window "frameAlloc" 127 138, window "frameAlloc" 155 161, window "frameAlloc" 164 170,
   window "frameAlloc" 176 200, window "frameAlloc" 219 223]

private def poolReturnNames : List (String × Selector) :=
  [("poolBalance", .rust ["20osdk_frame_allocator5pools9balancing7balance"])]

private def poolReturnSpans : List Window :=
  [window "globalAllocChunk" 139 140, window "poolAlloc" 137 143,
   window "poolAlloc" 166 172, window "poolAlloc" 197 203, window "poolAlloc" 206 220]

private def poolBalanceNames : List (String × Selector) :=
  [("balanceToLocal", .rust ["20osdk_frame_allocator5pools9balancing10balance_toKj20_Kj12_"]),
   ("balanceToGlobal", .rust ["20osdk_frame_allocator5pools9balancing10balance_toKj12_Kj20_"])]

private def poolBalanceSpans : List Window :=
  [window "poolBalance" 0 2, window "poolBalance" 6 68, window "poolBalance" 92 143,
   window "poolBalance" 165 187]

private def poolBalanceLocalSpans : List Window :=
  [window "poolBalance" 3 5, window "poolBalance" 69 91, window "poolBalance" 144 164]

private def poolSplitSpans : List Window := [window "globalAllocChunk" 53 125]

private def poolTransferNames : List (String × Selector) :=
  [("localInsertChunk", .rust ["20osdk_frame_allocator3set","8BuddySetKj12_E12insert_chunk"])]

private def poolTransferSpans : List Window := [window "balanceToLocal" 0 80]

private def tableNames : List (String × Selector) :=
  [("tableClaim", .rust ["8MetaSlot15get_from_unused","17PageTablePageMeta","14KernelPtConfig"]),
   ("allocFailure", .rust ["4core6result13unwrap_failed","4ostd5error5Error"])]

private def tableSpans : List Window :=
  [window "newKernelTable" 18 36, window "newKernelTable" 100 107,
   window "tableClaim" 0 1, window "tableClaim" 7 29, window "tableClaim" 46 51]

private def tableGuardNames : List (String × Selector) :=
  [("rootLock", .rust ["8FrameRef","17PageTablePageMeta","12UserPtConfig","4lock"])]

private def tableGuardSpans : List Window := [window "newKernelTable" 37 53]

private def tableLockSpans : List Window := [window "rootLock" 0 17, window "rootLock" 30 30]

private def tableLoopNames : List (String × Selector) :=
  [("tableAllocEntry", .rust ["4node5entry","14KernelPtConfig","13alloc_if_none"])]

private def tableLoopSpans : List Window := [window "newKernelTable" 54 99]

private def tableCursorNames : List (String × Selector) :=
  [("cursorNew", .rust ["10page_table6cursor","6Cursor","14KernelPtConfigE3new"]),
   ("cursorDfs", .rust ["10page_table6cursor7locking16dfs_acquire_lock","14KernelPtConfig"])]

private def tableCursorSpans : List Window :=
  [window "initKernelTable" 44 76, window "cursorNew" 0 294]

private def tableDfsSpans : List Window := [window "cursorDfs" 0 126]
private def tableKernelSpans : List Window :=
  [window "initKernelTable" 379 447, window "initKernelTable" 462 484,
   window "initKernelTable" 531 543]
private def tableOnceNames : List (String × Selector) :=
  [("kernelPageTable", .rust ["4ostd2mm6kspace17KERNEL_PAGE_TABLE"]),
   ("kernelTableSlow", .rust ["14KernelPtConfig","18try_call_once_slow","22init_kernel_page_table"])]
private def tableOnceSpans : List Window :=
  [window "initKernelTable" 485 489, window "initKernelTable" 570 575,
   window "kernelTableSlow" 0 24, window "kernelTableSlow" 97 103,
   window "initKernelTable" 529 530]
private def tableActivateNames : List (String × Selector) :=
  [("activateKernelTable", .rust ["4ostd2mm6kspace26activate_kernel_page_table"])]
private def tableActivateSpans : List Window :=
  [window "ostdInit" 77 78, window "activateKernelTable" 0 30]
private def lateNames : List (String × Selector) :=
  [("rcuMonitor", .rust ["4ostd4sync3rcu11RCU_MONITOR"]),
   ("bootInfo", .rust ["4ostd4boot4INFO"]),
   ("rcuSlow", .rust ["10RcuMonitor","18try_call_once_slow"])]
private def lateSpans : List Window :=
  [window "ostdInit" 79 92, window "ostdInit" 135 138]
private def rcuSpans : List Window := [window "rcuSlow" 0 14]
private def monitorNames : List (String × Selector) :=
  [("monitorNew", .rust ["4ostd4sync3rcu7monitor","10RcuMonitor3new"]),
   ("monitorGrow", .rust ["8smallvec","8SmallVecAyj2_E8try_grow"])]
private def monitorSpans : List Window :=
  [window "rcuSlow" 15 16, window "rcuSlow" 35 37, window "monitorNew" 0 16]
private def resizeNames : List (String × Selector) :=
  [("monitorResize", .rust ["8smallvec","8SmallVecAyj2_E6resize"])]
private def resizeSpans : List Window := [window "monitorNew" 19 31]
private def resizeBodySpans : List Window := [window "monitorResize" 0 14]
private def tableCopySpans : List Window := [window "initKernelTable" 77 90]
private def tableDescriptorNames : List (String × Selector) :=
  [("largestPages", .rust ["4ostd2mm10page_table13largest_pages","6kspace14KernelPtConfig"])]
private def tableDescriptorSpans : List Window :=
  [window "initKernelTable" 215 285, window "initKernelTable" 300 378, window "largestPages" 0 23]
private def tableMapNames : List (String × Selector) :=
  [("cursorMap", .rust ["10page_table6cursor","9CursorMut","14KernelPtConfigE3map"])]
private def tableMapSpans : List Window := [window "initKernelTable" 91 143]
private def tableEntryNames : List (String × Selector) :=
  [("replaceEntry", .rust ["10page_table6cursor","9CursorMut","14KernelPtConfigE17replace_cur_entry"]),
   ("mapPanic", .rust ["4core9panicking9panic_fmt"])]
private def tableEntrySpans : List Window :=
  [window "cursorMap" 0 70, window "cursorMap" 320 326]
private def tableReplaceNames : List (String × Selector) :=
  [("pteReplace", .rust ["10page_table4node5entry","5Entry","14KernelPtConfigE7replace"])]
private def tableReplaceSpans : List Window := [window "replaceEntry" 0 39]
private def tableReplacedSpans : List Window :=
  [window "replaceEntry" 40 47, window "replaceEntry" 81 90]
private def tableMapTailNames : List (String × Selector) :=
  [("moveForward", .rust ["10page_table6cursor","6Cursor","12UserPtConfigE12move_forward"])]
private def tableAdvanceSpans : List Window :=
  [window "moveForward" 0 42]
private def tableMapTailSpans : List Window :=
  [window "cursorMap" 71 73, window "cursorMap" 205 220]
private def tableDownNames : List (String × Selector) :=
  [("cursorDrop", .rust ["10page_table6cursor","6Cursor","14KernelPtConfig","4Drop4drop"]),
   ("unlockCursor", .rust ["10page_table6cursor7locking16dfs_release_lock","14KernelPtConfig"])]
private def tableDownSpans : List Window :=
  [window "cursorMap" 86 95, window "cursorMap" 101 131, window "cursorMap" 192 195,
   window "initKernelTable" 159 162, window "cursorDrop" 0 39]
private def tableUnlockSpans : List Window :=
  [window "unlockCursor" 0 56, window "unlockCursor" 63 73, window "unlockCursor" 84 100]
private def tableRecursiveSpans : List Window :=
  [window "unlockCursor" 57 62, window "unlockCursor" 74 83]
private def tableResumeSpans : List Window :=
  [window "cursorMap" 131 138, window "cursorMap" 173 180, window "cursorMap" 97 100,
   window "initKernelTable" 162 214]
private def tableInstallSpans : List Window := [window "pteReplace" 0 213]

private def tableAllocEntrySpans : List Window := [window "tableAllocEntry" 0 100]
private def tableAllocFailureSpans : List Window := [window "tableAllocEntry" 101 108]

private def poolLocalSpans : List Window :=
  [padded "localInsertChunk" 0 70, window "localInsertChunk" 103 160,
   window "localInsertChunk" 234 239]

private def poolFinishNames : List (String × Selector) :=
  [("dropLast", .rust ["4ostd2mm5frame4meta","8MetaSlot18drop_last_in_place"]),
   ("onDrop", .rust ["20osdk_frame_allocator5chunk12FreeHeadMeta","12AnyFrameMeta7on_drop"])]

private def poolFinishSpans : List Window :=
  [window "globalAllocChunk" 126 138, window "dropLast" 0 32, window "onDrop" 0 0]

private def blockNames : List (String × Selector) :=
  [("cpuLocalStorages", .rust ["4ostd3cpu5local18CPU_LOCAL_STORAGES"]),
   ("fdtU32", .rust ["7FdtData3u32"])]

private def spillSpans : List Window :=
  [window "copyBsp" 96 99, window "copyBsp" 122 125]

private def formatNames : List (String × Selector) :=
  [("fmtNames", .switchTable ["4ostd3log5level", "7Display3fmt"]),
   ("fmtPad", .rust ["4core3fmt", "9Formatter3pad"]),
   ("fmtStrDisplay", .rust ["4core3fmteNtB5_7Display3fmt"]),
   ("fmtArgsDisplay", .rust ["4core3fmtNtB5_9ArgumentsNtB5_7Display3fmt"]),
   ("fmtIntegral", .rust ["4core3fmtNtB5_9Formatter12pad_integral"]),
   ("fmtPrefix", .rust ["4core3fmt", "9Formatter12pad_integral12write_prefix"]),
   ("fmtLowerHex", .rust ["4core3fmt3numjNtB7_8LowerHex3fmt"])]

private def formatSpans : List Window :=
  [window "fmtWrite" 0 70, window "fmtWrite" 98 124, window "fmtWrite" 132 165,
   window "fmtLevel" 0 13, window "fmtPad" 0 16, window "fmtPad" 76 92,
   window "writeStr" 0 12, window "fmtArgs" 0 2, window "fmtName" 0 7,
   window "fmtArgsDisplay" 0 6, window "fmtStrDisplay" 0 5,
   window "fmtRange" 0 8, window "fmtRange" 16 19, window "fmtRange" 25 32,
   window "fmtRange" 39 42, window "fmtRange" 52 58, window "fmtLowerHex" 0 28,
   window "fmtIntegral" 0 27, window "fmtIntegral" 64 76, window "fmtIntegral" 133 151,
   window "fmtPrefix" 0 11, window "fmtPrefix" 19 19, window "fmtPrefix" 31 38,
   window "writeLog" 75 78, window "writeLog" 81 85]

/-- Assembly labels have no ELF size. For them scan only the instruction
prefix requested by the boot proof. For functions use the ELF symbol size.
Widths are hints for both the Lean elaborator and the replay generators. -/
private def instructionWidths (img : Image) (t : Symbols) (id : String) (sym : Binding) :
    IO (Option String) := do
  let count := match id with
    | "_start" => 77
    | "bsp_boot_virt" => 14
    | "bsp_zero_bss_loop" => 4
    | "bsp_zero_bss_end" => 5
    | _ => 0
  let entry := t.start + sym.index * 24
  let size := readLE t.file.byte (entry + 16) 8
  if count == 0 && (t.file.byte (entry + 4)).toNat % 16 != 2 then return none
  let a := sym.addr.toNat
  let some seg := img.segments.find? (fun s => s.flags &&& 1 == 1 && s.va ≤ a && a < s.va + s.filesz)
    | throw (IO.userError s!"missing executable symbol {id}")
  let limit := if count == 0 then size else seg.va + seg.filesz - a
  unless a % 2 == 0 && limit > 0 && a + limit ≤ seg.va + seg.filesz do
    throw (IO.userError s!"invalid executable extent for {id}")
  let mut off := 0
  let mut widths := ""
  while off < limit && (count == 0 || widths.length < count) do
    let byte := (t.file.byte (seg.offset + (a - seg.va) + off)).toNat
    let width := if byte % 4 == 3 then 4 else 2
    if byte % 32 == 31 || off + width > limit then
      throw (IO.userError s!"invalid RV64IMAC instruction width at {id}+{hex off}")
    widths := widths.push (if width == 4 then '4' else '2')
    off := off + width
  unless count == 0 || widths.length == count do
    throw (IO.userError s!"truncated assembly symbol {id}")
  return some widths

private def generate (img : Image) (tables : List (String × String)) (bindings : List (String × Binding))
    (keys : List (String × Selector)) (ranges : List Window)
    (bindingName snapshotName : String) (ns := "M0.KA")
    (pointers : List (String × String × Nat) := []) : IO String := do
  let mut decls := ""
  let mut checks := #[]
  for (id, _) in keys do
    let some ⟨name, i, a⟩ := bindings.lookup id | throw (IO.userError s!"unknown symbol {id}")
    decls := decls ++ s!"def {id} : BitVec 64 := {hex a.toNat}\n"
    if let some widths := tables.lookup id then
      decls := decls ++ s!"def {id}.widths : String := {reprStr widths}\n"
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
  for ⟨id, first, last, extra⟩ in ranges do
    let some widths := tables.lookup id | throw (IO.userError s!"missing code symbol {id}")
    let some offsets := M0.Instruction.offsets widths | throw (IO.userError s!"bad widths for {id}")
    unless first ≤ last && last < widths.length do
      throw (IO.userError s!"invalid fetch indices {id}[{first}..{last}]")
    let start := offsets[first]!
    let stop := offsets[last]! + 4 + extra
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
  return "import M0.Code.Instruction\n" ++ imports ++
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
  let keys := names ++ initNames ++ blockNames ++ formatNames ++ poolNames ++ poolGlobalNames ++
    poolReturnNames ++ poolBalanceNames ++ poolFinishNames ++ poolTransferNames ++ tableNames ++
    tableGuardNames ++ tableLoopNames ++ tableCursorNames ++ tableMapNames ++ tableEntryNames ++
    tableReplaceNames ++ tableMapTailNames ++ tableDownNames ++ tableDescriptorNames ++
    tableOnceNames ++ tableActivateNames ++ lateNames ++ monitorNames ++ resizeNames
  let ids := keys.map Prod.fst
  unless ids.eraseDups.length == ids.length do
    throw (IO.userError "duplicate snapshot binding identifier")
  let bindings ← resolveAll syms keys
  let mut tables := []
  for (id, sym) in bindings do
    if let some widths ← instructionWidths img syms id sym then
      tables := (id, widths) :: tables
  let boot ← generate img tables bindings names spans "bindings" "snapshot"
  let kernel ← generate img tables bindings initNames initSpans "initBindings" "initSnapshot"
  outputFile args "M0/Code/Image.lean" boot
  outputFile args "M0/Code/InitImage.lean" kernel
  let formatImage ← generate img tables bindings formatNames formatSpans "formatBindings" "formatSnapshot"
    (pointers := [("fmtInfoText", "fmtNames", 6)])
  outputFile args "M0/Code/FormatImage.lean" formatImage
  let pool ← generate img tables bindings poolNames poolSpans "poolBindings" "poolSnapshot"
  outputFile args "M0/Code/PoolImage.lean" pool
  let global ← generate img tables bindings poolGlobalNames poolGlobalSpans
    "poolGlobalBindings" "poolGlobalSnapshot"
  outputFile args "M0/Code/PoolGlobalImage.lean" global
  let ret ← generate img tables bindings poolReturnNames poolReturnSpans
    "poolReturnBindings" "poolReturnSnapshot"
  outputFile args "M0/Code/PoolReturnImage.lean" ret
  let balance ← generate img tables bindings poolBalanceNames poolBalanceSpans
    "poolBalanceBindings" "poolBalanceSnapshot"
  outputFile args "M0/Code/PoolBalanceImage.lean" balance
  let finish ← generate img tables bindings poolFinishNames poolFinishSpans
    "poolFinishBindings" "poolFinishSnapshot"
  outputFile args "M0/Code/PoolFinishImage.lean" finish
  let transfer ← generate img tables bindings poolTransferNames poolTransferSpans
    "poolTransferBindings" "poolTransferSnapshot"
  outputFile args "M0/Code/PoolTransferImage.lean" transfer
  let table ← generate img tables bindings tableNames tableSpans "tableBindings" "tableSnapshot"
  outputFile args "M0/Code/TableImage.lean" table
  let guardImage ← generate img tables bindings tableGuardNames tableGuardSpans
    "tableGuardBindings" "tableGuardSnapshot"
  outputFile args "M0/Code/TableGuardImage.lean" guardImage
  let loopImage ← generate img tables bindings tableLoopNames tableLoopSpans
    "tableLoopBindings" "tableLoopSnapshot"
  outputFile args "M0/Code/TableLoopImage.lean" loopImage
  let cursorImage ← generate img tables bindings tableCursorNames tableCursorSpans
    "tableCursorBindings" "tableCursorSnapshot"
  outputFile args "M0/Code/TableCursorImage.lean" cursorImage
  let descImage ← generate img tables bindings tableDescriptorNames tableDescriptorSpans
    "tableDescriptorBindings" "tableDescriptorSnapshot"
  outputFile args "M0/Code/TableDescriptorImage.lean" descImage
  let onceImage ← generate img tables bindings tableOnceNames tableOnceSpans
    "tableOnceBindings" "tableOnceSnapshot"
  outputFile args "M0/Code/TableOnceImage.lean" onceImage
  let activateImage ← generate img tables bindings tableActivateNames tableActivateSpans
    "tableActivateBindings" "tableActivateSnapshot"
  outputFile args "M0/Code/TableActivateImage.lean" activateImage
  let lateImage ← generate img tables bindings lateNames lateSpans "lateBindings" "lateSnapshot"
  outputFile args "M0/Code/LateImage.lean" lateImage
  let rcuImage ← generate img tables bindings [] rcuSpans "rcuBindings" "rcuSnapshot"
  outputFile args "M0/Code/RcuImage.lean" rcuImage
  let monitorImage ← generate img tables bindings monitorNames monitorSpans
    "monitorBindings" "monitorSnapshot"
  outputFile args "M0/Code/MonitorImage.lean" monitorImage
  let resizeImage ← generate img tables bindings resizeNames resizeSpans
    "resizeBindings" "resizeSnapshot"
  outputFile args "M0/Code/ResizeImage.lean" resizeImage
  let resizeBody ← generate img tables bindings [] resizeBodySpans
    "resizeBodyBindings" "resizeBodySnapshot"
  outputFile args "M0/Code/ResizeBodyImage.lean" resizeBody
  let mapImage ← generate img tables bindings tableMapNames tableMapSpans
    "tableMapBindings" "tableMapSnapshot"
  outputFile args "M0/Code/TableMapImage.lean" mapImage
  let entryImage ← generate img tables bindings tableEntryNames tableEntrySpans
    "tableEntryBindings" "tableEntrySnapshot"
  outputFile args "M0/Code/TableEntryImage.lean" entryImage
  let replaceImage ← generate img tables bindings tableReplaceNames tableReplaceSpans
    "tableReplaceBindings" "tableReplaceSnapshot"
  outputFile args "M0/Code/TableReplaceImage.lean" replaceImage
  let tailImage ← generate img tables bindings tableMapTailNames tableMapTailSpans
    "tableMapTailBindings" "tableMapTailSnapshot"
  outputFile args "M0/Code/TableMapTailImage.lean" tailImage
  let downImage ← generate img tables bindings tableDownNames tableDownSpans
    "tableDownBindings" "tableDownSnapshot"
  outputFile args "M0/Code/TableDownImage.lean" downImage
  let unlockImage ← generate img tables bindings [] tableUnlockSpans "" "tableUnlockSnapshot"
  outputFile args "M0/Code/TableUnlockImage.lean" unlockImage
  let recursiveImage ← generate img tables bindings [] tableRecursiveSpans "" "tableRecursiveSnapshot"
  outputFile args "M0/Code/TableRecursiveImage.lean" recursiveImage
  let resumeImage ← generate img tables bindings [] tableResumeSpans "" "tableResumeSnapshot"
  outputFile args "M0/Code/TableResumeImage.lean" resumeImage
  let blocks ← generate img tables bindings blockNames [] "extraBindings" "" "M0.Runtime.Blocks"
  outputFile args "M0/Code/Blocks/Bindings.lean" blocks
  for (name, file, ranges) in [("spill", "Spill", spillSpans), ("metadata", "Metadata", metadataSpans),
      ("allocator", "Allocator", allocatorSpans), ("poolMiss", "PoolMiss", poolMissSpans),
      ("poolRemove", "PoolRemove", poolRemoveSpans), ("poolSplit", "PoolSplit", poolSplitSpans),
      ("poolLocal", "PoolLocal", poolLocalSpans), ("poolZero", "PoolZero", poolZeroSpans),
      ("poolCache", "PoolCache", poolCacheSpans), ("poolHit", "PoolHit", poolHitSpans),
      ("poolLocalTake", "PoolLocalTake", poolLocalTakeSpans),
      ("poolLocalSuccess", "PoolLocalSuccess", poolLocalSuccessSpans),
      ("poolBalanceLocal", "PoolBalanceLocal", poolBalanceLocalSpans),
      ("poolSelect", "PoolSelect", poolSelectSpans),
      ("tableLock", "TableLock", tableLockSpans),
      ("tableDfs", "TableDfs", tableDfsSpans),
      ("tableKernel", "TableKernel", tableKernelSpans),
      ("tableCopy", "TableCopy", tableCopySpans),
      ("tableInstall", "TableInstall", tableInstallSpans),
      ("tableReplaced", "TableReplaced", tableReplacedSpans),
      ("tableAdvance", "TableAdvance", tableAdvanceSpans),
      ("tableAllocFailure", "TableAllocFailure", tableAllocFailureSpans),
      ("tableAllocEntry", "TableAllocEntry", tableAllocEntrySpans)] do
    let snap ← generate img tables bindings [] ranges "" (name ++ "Snapshot")
    outputFile args ("M0/Code/" ++ file ++ "Image.lean") snap
  let count := spans.length + initSpans.length + metadataSpans.length + allocatorSpans.length +
    spillSpans.length + formatSpans.length + poolSpans.length + poolMissSpans.length +
    poolGlobalSpans.length + poolRemoveSpans.length + poolReturnSpans.length +
    poolBalanceSpans.length + poolBalanceLocalSpans.length + poolSplitSpans.length +
    poolFinishSpans.length + poolTransferSpans.length +
    poolLocalSuccessSpans.length + poolLocalTakeSpans.length + poolSelectSpans.length + poolLocalSpans.length + poolZeroSpans.length + poolCacheSpans.length + poolHitSpans.length +
    tableSpans.length + tableGuardSpans.length + tableLockSpans.length + tableLoopSpans.length +
    tableAllocEntrySpans.length + tableAllocFailureSpans.length + tableCursorSpans.length +
    tableDescriptorSpans.length + tableKernelSpans.length + tableOnceSpans.length +
    tableActivateSpans.length + lateSpans.length + rcuSpans.length + monitorSpans.length + resizeSpans.length +
    resizeBodySpans.length + tableDfsSpans.length + tableCopySpans.length + tableMapSpans.length + tableEntrySpans.length +
    tableReplaceSpans.length + tableInstallSpans.length + tableReplacedSpans.length +
    tableAdvanceSpans.length + tableMapTailSpans.length + tableDownSpans.length + tableUnlockSpans.length +
    tableRecursiveSpans.length + tableResumeSpans.length
  IO.println s!"Checked {keys.length} ELF symbols and {count} code ranges."
