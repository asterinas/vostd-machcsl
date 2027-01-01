import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ResumeProof

/-! Return from recursive DFS release to the next Cursor::new call
over the tracked descriptor interval. The direct-map pages are framed. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open Report (Word)
variable {allow : PAddr → Prop}
open PadIntegral (Read)
variable {u : State} {x : BitVec 32} {m n : Memory} {child : PAddr}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
include hc image p

theorem resume (drop : DroppedTail b t u r a word)
    (ret : DirectMap.Release.Branch.Returned b u v (a+4096) cursorDepth allow) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (jumpPc (u.regs.get 1))
      (v.own cpu) cleanupRows KA.cursorNew (z.own cpu) ∧ Resumed b t z a word allow := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨w,inspect,test⟩ := DirectMap.Empty.run cpu hc image access (drop.empty ret p)
  obtain ⟨z,path,out⟩ := DirectMap.Next.run cpu hc image access (drop.next ret p test).1
  rw [drop.args.link,show jumpPc Drop.returnPC = Drop.returnPC by decide +kernel]
  exact ⟨z,inspect.append path,drop.resumed ret p test out⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
