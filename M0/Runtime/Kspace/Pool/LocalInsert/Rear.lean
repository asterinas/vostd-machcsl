import M0.Runtime.Kspace.Pool.LocalInsert.Check
import M0.Runtime.FrameAllocator.Insertion.Push
import M0.Runtime.FrameAllocator.Insertion.Publish
import M0.Runtime.FrameAllocator.Insertion.Count
import M0.Runtime.FrameAllocator.Insertion.Links

/-! The dispatcher below checks the same label twice if the probe
assigned a fresh one. The common splice updates either the tail
pointer or the old head's previous pointer. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert.Rear
open MachCSL M0.Early FrameAllocator.Insertion Metadata

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def order := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [103]]
def test := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [104],rv_pc% KA.localInsertChunk [111]]
def install := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [128],rv_pc% KA.localInsertChunk [129]]
def tag (reuse : Bool) := if reuse then rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [111]]
  else rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [129]]
def go (reuse : Bool) := if reuse then rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [112],rv_pc% KA.localInsertChunk [114]]
  else rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [130],rv_pc% KA.localInsertChunk [132]]
def empty := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [114],rv_pc% KA.localInsertChunk [117]]
def replace := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [117],rv_pc% KA.localInsertChunk [119]]
def prev := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [119]]
def jump := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [120],rv_pc% KA.localInsertChunk [121]]
def prior := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [132]]
def move := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [133],rv_pc% KA.localInsertChunk [135]]
def tail := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [137],rv_pc% KA.localInsertChunk [138]]
def first := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [138]]
def second := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [139]]
def count := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [140],rv_pc% KA.localInsertChunk [146]]
def pop := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [146],rv_pc% KA.localInsertChunk [161]]

def labelRows := [(entry+288,order)] ++ code test
def newId := Issue.rows (entry+326) insertIssue ++ code install
def tagRows (reuse : Bool) := [(Publish.tagPC (entry+306) reuse,tag reuse)] ++ code (go reuse)
def emptyRows := code (empty ++ replace ++ tail)
def moreRows := [(entry+356,prior)] ++ code (move ++ replace) ++ [(entry+322,prev)] ++ code jump
def links := [(entry+368,first),(entry+370,second)]
def spliceRows (xs : List PAddr) := if xs.isEmpty then emptyRows else moreRows

def route (reuse : Bool) (xs : List PAddr) :=
  (labelRows ++ if reuse then [] else newId) ++ (tagRows reuse ++ spliceRows xs) ++
    links ++ code count ++ code pop

def rows := labelRows ++ newId ++ tagRows true ++ tagRows false ++ emptyRows ++
  [(entry+356,prior)] ++ code move ++ [(entry+322,prev)] ++ code jump ++ links ++ code count ++ code pop

theorem testLinked : test.map Site.instruction = Push.ops (entry+290) (entry+292) 18 0x16c := by
  kernel_rfl

theorem installLinked : install.map Site.instruction = Publish.initOps (entry+306) := by kernel_rfl

theorem goLinked (reuse : Bool) : (go reuse).map Site.instruction =
    Publish.goOps (entry+306) reuse := by cases reuse <;> kernel_rfl

theorem emptyLinked : (empty ++ replace ++ tail).map Site.instruction =
    Publish.emptyOps (entry+306) := by kernel_rfl

theorem moreLinked : (move ++ replace).map Site.instruction =
    Publish.moreOps (entry+306) := by kernel_rfl

theorem jumpLinked : jump.map Site.instruction =
    [⟨entry+306+18,entry+306+20,.jump 0 44⟩] := by kernel_rfl

theorem countLinked : count.map Site.instruction = Count.ops (entry+372) 18 := by kernel_rfl
theorem popLinked : pop.map Site.instruction = Callee.Frame.restoreOps 192 (entry+388) := by
  kernel_rfl

end M0.Runtime.Kspace.Pool.LocalInsert.Rear
