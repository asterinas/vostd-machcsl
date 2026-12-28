import M0.Code.Elf
import MachCSL.Binary.Embed

/-! Local QEMU inputs shared by the configuration regressions and boot proofs. -/
namespace M0.ConfigChecks
open MachCSL

def dt1 : File := binary_file% ".lake/m0/virt.dtb"
def dt2 : File := binary_file% ".lake/m0/virt-2-64.dtb"
def dt4 : File := binary_file% ".lake/m0/virt-4-128.dtb"
def dt8 : File := binary_file% ".lake/m0/virt-8-256.dtb"

end M0.ConfigChecks
