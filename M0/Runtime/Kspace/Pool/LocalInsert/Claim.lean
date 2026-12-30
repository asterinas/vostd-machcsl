import M0.Runtime.Kspace.Pool.LocalInsert.Front
import M0.Runtime.FrameAllocator.Insertion.ActivatePath

namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early Metadata FrameAllocator.Insertion

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

def cas : Claim.Loop where
  pc := rv_pc% KA.localInsertChunk [30]
  lr := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [30]]
  check := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [31]]
  sc := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [32]]
  back := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [33]]
  src := 11
  old := 10
  expected := 12
  result := 13
  off := 0x236

def activate : Activate.Code where
  loop := cas
  prep := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [34],rv_pc% KA.localInsertChunk [37]]
  first := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [37]]
  second := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [38]]
  order := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [39]]
  vtable := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [40]]
  publish := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [42]]
  flag := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [41],rv_pc% KA.localInsertChunk [42]]
  selectList := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [43],rv_pc% KA.localInsertChunk [44]]
  upper := PcRel.upper (rv_pc% KA.localInsertChunk [35]) FrameAllocator.Enlist.table

private def selection := activate.selectList

theorem activateLinked : Activate.Linked (entry+76) activate := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro s; kernel_rfl
  · exact {}
  · exact {}
  · exact {}
  · exact {}
  · intro s; kernel_rfl
  · exact {}
  intro s
  apply Instruction.link (ops := rv_ops% selection) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 27)]
  rfl

end M0.Runtime.Kspace.Pool.LocalInsert
