import M0.Memory.Regions.Reserved.Part7

namespace M0.Regions.Reserved
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem step8 : Certificate cut8 cut9 route8 := by
  intro r lo gap ro dt
  kernel_rfl

end M0.Regions.Reserved
