import MachCSL.Binary.Symbols

/-! Additional linker symbols for multi-hart startup. The index is
a lookup hint checked by Image.checkSymbols against the linked ELF. -/

namespace M0.Runtime.Blocks

def cpuLocalStorages : BitVec 64 := 0xffffffff8028c470

def extraBindings : List MachCSL.Binary.Binding :=
  [⟨"_RNvNtNtCs8fCebABjz0x_4ostd3cpu5local18CPU_LOCAL_STORAGES", 8090, cpuLocalStorages⟩]

end M0.Runtime.Blocks
