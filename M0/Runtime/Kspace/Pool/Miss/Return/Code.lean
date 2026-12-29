import M0.Runtime.Kspace.Pool.Miss.Code
import M0.Runtime.Kspace.Pool.Order.Code

/-! A failed local search returns a zero discriminant. The caller
branches past the success path to its first sstatus read. -/
namespace M0.Runtime.Kspace.Pool.Miss.Return
open MachCSL M0.Early

def entry := rv_pc% KA.localAllocChunk [159]
def popPC := rv_pc% KA.localAllocChunk [161]
def exitPC := rv_pc% KA.poolAlloc [145]

def empty := rv_sites% KA.poolMissSnapshot [entry,popPC]
def pop := rv_sites% KA.poolMissSnapshot [popPC,rv_pc% KA.localAllocChunk [176]]
def test := rv_sites% KA.poolMissSnapshot [Order.returnPC,rv_pc% KA.poolAlloc [131]]
def sites := empty ++ pop ++ test
def rows := code sites

theorem size : rows.length = 19 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Miss.Return
