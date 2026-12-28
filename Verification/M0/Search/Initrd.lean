import Verification.M0.Search.Generate

namespace M0.FileChecks.Initrd
open M0.Runtime M0.Runtime.Reloc.Family.Queries

set_option maxHeartbeats 192000000
set_option maxRecDepth 65536

def entry : Checked Stack.Window.deep deepWrite 2583 :=
  ⟨search_piece% initrd normal 0 0 2583,by kernel_rfl⟩

def bridge1 : Checked Stack.Window.deep deepWrite 114 :=
  ⟨search_piece% initrd bridge 3629 0 114,by kernel_rfl⟩

def finish : Checked Stack.Window.deep deepWrite 1365 :=
  ⟨search_piece% initrd normal 3824 1 1365,by kernel_rfl⟩

end M0.FileChecks.Initrd
