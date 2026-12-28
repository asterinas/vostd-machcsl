import Verification.M0.BootProof
import Verification.M0.Fixtures

namespace M0.ConfigChecks.Eight

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

derive_boot dt8 as chosen, tables, initrd, ready

end M0.ConfigChecks.Eight
