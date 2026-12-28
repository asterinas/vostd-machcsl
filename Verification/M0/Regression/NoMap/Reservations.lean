import Verification.M0.Regression.NoMap.File

namespace M0.NoMap
open M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

check_run target, reservations as reservations_ok

end M0.NoMap
