import M0.Code.PoolGlobalImage
import M0.Runtime.Kspace.Pool.Code

/-! The global fallback takes the SIE-clear branch and bypasses the
spin loop after the first successful atomic OR. -/
namespace M0.Runtime.Kspace.Pool.Acquire
open MachCSL M0.Bare M0.Early

def entry := rv_pc% KA.poolAlloc [145]
def preparePC := rv_pc% KA.poolAlloc [150]
def amoPC := rv_pc% KA.poolAlloc [152]
def testPC := rv_pc% KA.poolAlloc [153]
def exitPC := rv_pc% KA.poolAlloc [159]

def status : Switch.Code :=
  [(entry, rv_row% KA.poolGlobalSnapshot [entry]),
   (rv_pc% KA.poolAlloc [146], rv_row% KA.poolGlobalSnapshot [rv_pc% KA.poolAlloc [146]]),
   (rv_pc% KA.poolAlloc [147], rv_row% KA.poolGlobalSnapshot [rv_pc% KA.poolAlloc [147]])]
def prepare := rv_sites% KA.poolGlobalSnapshot [preparePC,amoPC]
def amo := rv_row% KA.poolGlobalSnapshot [amoPC]
def test := rv_sites% KA.poolGlobalSnapshot [testPC,rv_pc% KA.poolAlloc [155]]
def rows := status ++ code prepare ++ [(amoPC,amo)] ++ code test

theorem size : rows.length = 8 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Acquire
