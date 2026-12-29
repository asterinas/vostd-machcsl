import M0.Code.Blocks
import M0.Runtime.Atomic

/-! The static table used for all boards. The ELF checker validates the
bytes of every entry, including the atomic and CSR implementations. -/

namespace M0.Runtime

def program : Replay.Program := Blocks.table {
  isa := Atomic.isa
  logger := Atomic.logger
  allocator := Atomic.allocator
  earlyAlloc := Atomic.earlyAlloc
  apOnce := Atomic.apOnce
  cpuStatus := Atomic.cpuStatus
  logStatus := Atomic.logStatus
  serial := Atomic.serial
  commandOnce := Atomic.commandOnce
}

end M0.Runtime
