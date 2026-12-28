import M0.Memory.Regions.Reserved.Part2

namespace M0.Regions.Reserved
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem step3 : Certificate cut3 cut4 route3 := by
  intro r lo gap ro dt
  kernel_rfl

end M0.Regions.Reserved
