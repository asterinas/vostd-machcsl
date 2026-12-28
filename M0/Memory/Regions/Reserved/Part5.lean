import M0.Memory.Regions.Reserved.Part4

namespace M0.Regions.Reserved
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem step5 : Certificate cut5 cut6 route5 := by
  intro r lo gap ro dt
  kernel_rfl

end M0.Regions.Reserved
