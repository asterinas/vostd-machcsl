import M0.Runtime.Init.KernelInit.ProcessorsSites

/-! Reuse the memcpy blocks already checked for processor-count
initialization. This path copies aligned words with no byte tail. -/
namespace M0.Runtime.WordCopy
open MachCSL M0.Early
open M0.KernelInit.Processors.Sites

def entry := KA.memcpy
def loopPC := rv_pc% KA.memcpyImpl [46]
def afterPC := rv_pc% KA.memcpyImpl [51]
def head := (memcpy_at0 ++ memcpyImpl_at0) ++ memcpyImpl_at3
def prepare := memcpyImpl_at16 ++ (memcpyImpl_at44 ++ memcpyImpl_at45)
def initial := head ++ prepare
def body := memcpyImpl_at46
def final := (memcpyImpl_at51 ++ memcpyImpl_at106) ++ memcpyImpl_at116
def sites := (initial ++ body) ++ final
def rows := code sites

def bytes (n : Nat) := BitVec.ofNat 64 (8 * n)

theorem size : rows.length = 29 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.WordCopy
