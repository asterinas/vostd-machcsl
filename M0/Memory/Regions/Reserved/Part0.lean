import M0.Memory.Regions.Reserved.Base

namespace M0.Regions.Reserved
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem step0 : Certificate cut0 cut1 route0 := by
  intro r lo gap ro dt
  kernel_rfl

end M0.Regions.Reserved
