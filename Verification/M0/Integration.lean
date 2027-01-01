import Verification.M0.Regression.DescriptorLimits
import Verification.M0.Regression.DirectMap
import Verification.M0.Regression.Handoff

/-! Day-to-day integration checks for the linked ELF and the selected DTB.
These cases exercise both launch contracts, nondefault handoff arguments,
allocator limits, the direct-map boundary and the two cursor releases. -/
