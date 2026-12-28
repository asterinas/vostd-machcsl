import M0.Memory.Regions.Reserved.Part0

namespace M0.Regions.Reserved
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem step1 : Certificate cut1 cut2 route1 := by
  intro r lo gap ro dt
  kernel_rfl

end M0.Regions.Reserved
