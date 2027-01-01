import M0.Certificates.Family.Queries.FindNext.Route

/-! Stack and read-only path locations for the linked argument and initrd calls. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL M0.Early
local instance siteWindow : Stack.Window := .whole

/-- The two linked call sites have different frames and different copies
of the path in the read-only segment. Each site is checked at run time
against the opening path or the first matching path. -/
def arguments : SiteInfo := ⟨0xcb70,0xce50,KA.sp-0x31e8,FindNext.chosen⟩
def initrdKey := rv_addr% KA.snapshot [(rv_pc% KA.initramfs [11]), (rv_pc% KA.initramfs [13])]
def initrd : SiteInfo := ⟨0xca40,0xcce0,Stack.addr 0xcda8,⟨initrdKey+1,6⟩⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
