import M0.Runtime.Format.Message

/-! Count the kernel sites in the continuation independently of the
earlier parser replay. Each nonempty slice executes its own ECALL,
advance, and either another load or the writer epilogue. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def servicePCs : Nat → List PAddr
  | 0 => []
  | 1 => requestPC :: (advance ++ done).map Site.pc
  | n+2 => requestPC :: ((advance ++ again).map Site.pc ++ servicePCs (n+1))

def infoPCs : List PAddr := (entrySites ++ sites).map Site.pc ++ servicePCs 4
def nestedPCs : List PAddr := infoPCs ++ literalPath.map Site.pc ++ servicePCs 2 ++ nextSites.map Site.pc

def messagePCs : List PAddr := nestedPCs ++ innerPath.map Site.pc ++ servicePCs body.length

theorem lengths : (infoPCs.length,infoPCs.eraseDups.length) = (116,101) ∧
    (nestedPCs.length,nestedPCs.eraseDups.length) = (246,137) ∧
    nestedPCs.count requestPC = 6 := by decide +kernel

theorem messageLength : (messagePCs.length,messagePCs.eraseDups.length) = (527,137) ∧
    messagePCs.count requestPC = 54 := by decide +kernel

def digitsPCs := messagePCs ++ rangePath.map Site.pc

theorem digitsLength : (digitsPCs.length,digitsPCs.eraseDups.length) = (592,191) ∧
    digitsPCs.count requestPC = 54 := by decide +kernel

/-- Each execution includes all three blocks and visits the same eight
loop sites once per byte. Count static PCs separately from iterations. -/
def integralPCs := digitsPCs ++ hexCode.sites.map Site.pc

theorem integralLength : (integralPCs.length,integralPCs.eraseDups.length) = (613,212) ∧
    integralPCs.count requestPC = 54 := by decide +kernel

theorem digitSteps {ds : List LowerHex.Byte} {b : BootConfig} {r q : RegMap} {v : PAddr}
    (out : LowerHex.Output hexLayout hexBuffer (digitsRegs b r v) (FrameMeta.trackedStart b) q ds) :
    let n := hexCode.setup.length + (ds.length * hexCode.loop.length + hexCode.call.length)
    n = 13 + 8 * ds.length ∧ 21 ≤ n ∧ n ≤ 141 := by
  obtain ⟨a,w,z⟩ := hexLengths
  have := out.nonempty
  have := out.bounds
  dsimp only
  rw [a,w,z]
  omega

theorem digitsEntry (b : BootConfig) (r : RegMap) (v : PAddr) :
    let out := digitsRegs b r v
    out.get 10 = FrameMeta.trackedStart b ∧ out.get 2 = hexSP ∧
    out.get 16 = innerSP ∧ out.get 15 = 0 ∧ out.get 1 = rangePC+0x34 := by
  dsimp only
  repeat' first | apply And.intro | kernel_rfl

end M0.Runtime.Format.Console
