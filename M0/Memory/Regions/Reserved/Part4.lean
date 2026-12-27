import M0.Memory.Regions.Reserved.Part3

namespace M0.Regions.Reserved
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem step4 : Certificate cut4 cut5 route4 := by
  intro r lo gap ro dt
  kernel_rfl

end M0.Regions.Reserved
