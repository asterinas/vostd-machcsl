import Verification.M0.Regression.Width.File

namespace M0.WidthProbe
open M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

check_query target, reservations as reservations_ok

end M0.WidthProbe
