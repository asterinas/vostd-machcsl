import Verification.M0.Search.Generate

namespace M0.FileChecks.Reservations
open M0.Runtime M0.Runtime.Reloc.Family.Queries

set_option maxHeartbeats 192000000
set_option maxRecDepth 65536

def entry : Checked Stack.Window.deep deepWrite 2763 :=
  ⟨search_piece% reserve normal 0 0 2763,by kernel_rfl⟩

def bridge1 : Checked Stack.Window.deep deepWrite 114 :=
  ⟨search_piece% reserve bridge 3809 0 114,by kernel_rfl⟩

def middleFirst : Checked Stack.Window.deep deepWrite 3510 :=
  ⟨search_piece% reserve normal 4004 1 3510,by kernel_rfl⟩

def middleRest : Checked Stack.Window.deep deepWrite 3774 :=
  ⟨search_piece% reserve normal 7514 1 3774,by kernel_rfl⟩

def middleBetween : Checked Stack.Window.deep deepWrite 500 :=
  ⟨search_piece% reserve between 11291 1 500,by kernel_rfl⟩

def middleLast : Checked Stack.Window.deep deepWrite 2789 :=
  ⟨search_piece% reserve normal 11794 1 2789,by kernel_rfl⟩

def bridge2 : Checked Stack.Window.deep deepWrite 114 :=
  ⟨search_piece% reserve bridge 15629 1 114,by kernel_rfl⟩

def exitFirst : Checked Stack.Window.deep deepWrite 3346 :=
  ⟨search_piece% reserve normal 15824 2 3346,by kernel_rfl⟩

def exitRest : Checked Stack.Window.deep deepWrite 3774 :=
  ⟨search_piece% reserve normal 19170 2 3774,by kernel_rfl⟩

def exitBetween : Checked Stack.Window.deep deepWrite 500 :=
  ⟨search_piece% reserve between 22947 2 500,by kernel_rfl⟩

def exitLast : Checked Stack.Window.deep deepWrite 204 :=
  ⟨search_piece% reserve normal 23450 2 204,by kernel_rfl⟩

end M0.FileChecks.Reservations
