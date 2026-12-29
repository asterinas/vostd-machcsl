import M0.Runtime.Allocation.CountDescriptor

/-! Independent global words at the entry to ISA initialization. The
ISA once flag is still zero. The logger's maximum has not been chosen,
so only the presence of its full slot is required. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open View Geometry Allocation M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Globals (b : BootConfig) (m : Memory) : Prop where
  lock : Report.Word m Report.alloc 4 0
  level : Report.Word m Logger.logPA 1 0
  base : Report.Word m globalPA 8 (Rust.linearVA b.dtb)
  len : Report.Word m (globalPA+8) 8 b.blobBytes
  tree : Report.Word m oncePA 4 2
  isa : Report.Word m (KA.highPA KA.isaExtensions + 16) 4 0
  serial : Report.Word m Rust.serialPA 4 2
  custom : Report.Word m (Logger.logPA+24) 1 0
  sample : Report.Word m Log.lookup 1 5
  state : Report.Word m Logger.statePA 8 0
  max : ∃ v, Report.Word m Logger.maxPA 8 v
  ptr : Report.Word m Report.storages 8 0
  length : Report.Word m (Report.storages+8) 8 0
  empty : Report.Word m flag 4 0
  offset : Report.Word m (wordAt sourcePA apHartWord) 8 0xffffffff00000000
  mode : Report.Word m (wordAt sourcePA flushWord) 8 8
  id : Report.Word m current 4 0
  cmd : Report.Word m (KA.highPA KA.cmdOnce) 4 0

end M0.Runtime.Reloc
