import M0.Runtime.Kspace.Cache.Enter.Code
import M0.Code.Project

/-! Both cache fields are accessed through s2. Read the signed offsets
from the same decoded LDs used by the execution proof. The first SD
must still write exactly the word read by the first LD. -/
namespace M0.Runtime.Kspace.Cache.Enter
open MachCSL M0.Early

def loadOffset (rd : BitVec 5) : List Instruction → Option (BitVec 12)
  | ⟨_,_,.load .ld target src off⟩ :: _ =>
    if src == 18 && target == rd then some off else none
  | _ => none

def borrowOffset := (loadOffset 10 (rv_ops% borrow)).get (by decide +kernel)
def countOffset := (loadOffset 11 (rv_ops% count)).get (by decide +kernel)

def borrowVA := KA.frameCache + borrowOffset.signExtend 64
def countVA := KA.frameCache + countOffset.signExtend 64
def borrowPA := physical borrowVA
def countPA := physical countVA

theorem separate : apart borrowPA 8 countPA 8 := by decide +kernel

end M0.Runtime.Kspace.Cache.Enter
