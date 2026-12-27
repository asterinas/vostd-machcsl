import Verification.M0.Search.Generate

namespace M0.FileChecks.Arguments
open M0.Runtime M0.Runtime.Reloc.Family.Queries

set_option maxHeartbeats 192000000
set_option maxRecDepth 65536

def entry : Checked Stack.Window.initial argsWrite 2579 :=
  ⟨search_piece% args normal 0 0 2579,by kernel_rfl⟩

def bridge1 : Checked Stack.Window.initial argsWrite 114 :=
  ⟨search_piece% args bridge 3625 0 114,by kernel_rfl⟩

def middle : Checked Stack.Window.initial argsWrite 4100 :=
  ⟨search_piece% args normal 3820 1 4100,by kernel_rfl⟩

def bridge2 : Checked Stack.Window.initial argsWrite 114 :=
  ⟨search_piece% args bridge 8966 1 114,by kernel_rfl⟩

def finish : Checked Stack.Window.initial argsWrite 1514 :=
  ⟨search_piece% args normal 9161 2 1514,by kernel_rfl⟩

end M0.FileChecks.Arguments
