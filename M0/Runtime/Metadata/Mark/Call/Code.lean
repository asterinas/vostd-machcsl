import M0.Code.MetadataImage
import M0.Runtime.Metadata.Mark.Select.Code
import M0.Runtime.Metadata.Mark.Geometry
import M0.Runtime.Metadata.Mark.Jump
import M0.Runtime.Metadata.Construct.Code
import M0.Runtime.Metadata.SegmentCall

/-! The jump table selects one of three call sites on the normalized
partition. Each site clips the lower address, invokes its own linked
constructor and tests the returned discriminant. -/
namespace M0.Runtime.Metadata.Mark.Call
open MachCSL M0.Early

inductive Job where
  | unknown | kernel | dtb

def Job.kind : Job → Kind
  | .unknown => .unknown
  | .kernel => .kernel
  | .dtb => .dtb

def Job.tag : Job → BitVec 8
  | .unknown => 1
  | .kernel => 4
  | .dtb => 5

def pc (j : Job) := target j.tag
def ret (j : Job) := pc j + 20

def sites : Job → List Site
  | .unknown => rv_sites% KA.metadataSnapshot [pc .unknown,(rv_pc% KA.frameMeta [493])]
  | .kernel => rv_sites% KA.metadataSnapshot [pc .kernel,(rv_pc% KA.frameMeta [520])]
  | .dtb => rv_sites% KA.metadataSnapshot [pc .dtb,(rv_pc% KA.frameMeta [529])]

def check (j : Job) := (sites j).take 2
def update (j : Job) := ((sites j).drop 2).take 1
def invoke (j : Job) := ((sites j).drop 3).take 3
def test (j : Job) := (sites j).drop 6
def start (j : Job) := (check j ++ update j) ++ invoke j
def rows (j : Job) := (Early.code (start j) ++ Construct.rowsAt j.kind.segment) ++
  Early.code (test j)

theorem size (j : Job) : (rows j).length = 115 ∧ ((rows j).map Prod.fst).Nodup := by
  cases j <;> decide +kernel

end M0.Runtime.Metadata.Mark.Call
