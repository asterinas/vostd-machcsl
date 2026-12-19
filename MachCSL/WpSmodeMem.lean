import MachCSL.WpSmodeMemLbu
import MachCSL.WpSmodeMemLd
import MachCSL.WpSmodeMemLw
import MachCSL.WpSmodeMemSb
import MachCSL.WpSmodeMemSd
import MachCSL.WpSmodeMemSw

/-! Supervisor loads and stores with Bare address translation.
Import this module to use all six execution rules. Each individual rule
uses the physical memory lemmas and tactics in `WpSmodeMemTac`. -/
