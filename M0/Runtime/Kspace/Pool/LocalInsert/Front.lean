import M0.Code.PoolLocalImage
import M0.Code.PoolTransferImage
import M0.Runtime.FrameAllocator.Insertion.EntryCode

namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early FrameAllocator.Insertion

def entry := KA.localInsertChunk

def front : Entry.Code where
  push := rv_sites% KA.poolLocalSnapshot [entry,rv_pc% KA.localInsertChunk [14]]
  setup := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [14],rv_pc% KA.localInsertChunk [16]]
  shift := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [16]]
  check := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [17],rv_pc% KA.localInsertChunk [25]]
  resume := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [25],rv_pc% KA.localInsertChunk [30]]
  badAlignment := 0x226
  badPointer := 0x240

theorem frontLinked : Entry.Linked entry front := by
  constructor <;> first | kernel_rfl | decide +kernel

end M0.Runtime.Kspace.Pool.LocalInsert
