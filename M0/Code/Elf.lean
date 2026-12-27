import MachCSL.Binary.Elf
import M0.Layout.BootConfig

/-! OSDK boots at a physical entry with a second high-half mapping. -/

namespace M0

abbrev File := MachCSL.Binary.File
abbrev Image := MachCSL.Binary.Image
abbrev Segment := MachCSL.Binary.Segment
export MachCSL.Binary (readLE chunkSize)
namespace File
export MachCSL.Binary.File (pack)
end File
def layout (va pa : Nat) : Bool := va == pa || va == 0xffffffff00000000 + pa

def File.loadFor (f : File) (b : BootConfig) : Option Image := f.loadWith layout b.ram

def File.load (f : File) : Option Image := File.loadFor f bootConfig

end M0
