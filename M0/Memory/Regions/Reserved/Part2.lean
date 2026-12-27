import M0.Memory.Regions.Reserved.Part1

namespace M0.Regions.Reserved
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem step2 : Certificate cut2 cut3 route2 := by
  intro r lo gap ro dt
  kernel_rfl

end M0.Regions.Reserved
