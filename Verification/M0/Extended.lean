import Verification.M0.Integration
import Verification.M0.Regression.Hardware
import Verification.M0.Regression.Automatic
import Verification.M0.Regression.ProfileLaunch
import Verification.M0.Regression.RelocatedResult
import Verification.M0.Regression.QueryPayload
import Verification.M0.Regression.RepeatedNop
import Verification.M0.Regression.RejectedInitrd
import Verification.M0.Regression.FindTail
import Verification.M0.Regression.SkipTail
import Verification.M0.Regression.TreeMemory
import Verification.M0.Regression.TreeFirst
import Verification.M0.Regression.TreeLibrary
import Verification.M0.Regression.SkipChildren
import Verification.M0.Regression.SkipCpus
import Verification.M0.Regression.SkipISA
import Verification.M0.Regression.WideNames
import Verification.M0.Regression.ISADistinct
import Verification.M0.Regression.ISALaunch

/-! Cross-layout and DTB regressions for changes to the parser, model or ELF.
Requires the four QEMU fixtures. Special-purpose tests with different input
requirements stay independently selectable. -/
