import MachCSL.Binary.Elf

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

def File.load (f : File) : Option Image := f.loadWith layout

end M0
