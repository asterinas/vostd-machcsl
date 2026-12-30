import M0.Code.Advance
import M0.Code.TableGuardImage
import M0.Code.TableLockImage
import M0.Runtime.AtomicAccess
import M0.Boot.PostFdt.CompareExchange

/-! The byte-lock fast path through the first compare-exchange.
Failure of SC.W retries at LR.W.AQ. A nonzero lock byte would enter
the separate spinning path at instruction 18. -/
namespace M0.Runtime.Kspace.Table.Lock
open MachCSL M0.Bare M0.Early M0.Mapped

def entry := KA.rootLock
def lrPC := rv_pc% KA.rootLock [8]
def scPC := rv_pc% KA.rootLock [14]
def afterPC := rv_pc% KA.rootLock [16]
def returnPC := rv_pc% KA.rootLock [30]

def setup := rv_sites% KA.tableLockSnapshot [entry,lrPC]
def retry : Switch.Code := rv_code% KA.tableLockSnapshot [lrPC,afterPC]
def leave := rv_sites% KA.tableLockSnapshot [afterPC,rv_pc% KA.rootLock [18]]
def ret := rv_sites% KA.tableLockSnapshot [returnPC,rv_pc% KA.rootLock [31]]
def rows := code setup ++ retry ++ code (leave ++ ret)

def exchange (va pa : PAddr) (av : va.toNat % 4 = 0) (ap : pa.toNat % 4 = 0) : CAS where
  start := lrPC
  lr := retry[0].2
  middle := (retry.drop 1).take 5
  store := scPC
  sc := retry[6].2
  back := retry[7].2
  src := 11
  old := 17
  tmp := 5
  off := -28
  va := va
  pa := pa
  valigned := av
  paligned := ap

theorem size : rows.length = 19 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Lock
