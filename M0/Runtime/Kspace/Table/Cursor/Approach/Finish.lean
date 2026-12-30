import M0.Runtime.Kspace.Table.Cursor.Approach.Lock
import M0.Runtime.Kspace.Table.Cursor.Copy.Link
import M0.Runtime.Kspace.Table.Cursor.New.Pack.Link
import M0.Runtime.Kspace.Table.Cursor.New.Return.Link

/-! Resume Cursor::new after DFS. Restore the argument registers
saved on entry and pass the returned cursor on to memcpy. -/
namespace M0.Runtime.Kspace.Table.Cursor.Approach
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u v : State} {a limit child : PAddr} {x : BitVec 32}
    {d : Nat} {f : Bytes}

def finishRows := (New.Pack.rows ++ New.Return.rows) ++ Copy.rows

structure Finished (u q v : State) (a limit : PAddr) (d : Nat) : Prop where
  limitReg : v.regs.get 19 = limit
  endReg : v.regs.get 21 = direct limit
  object : New.Return.Object q.mem a limit d
  prepared : ∃ w x y, Copy.Ready q d 0 w x y ∧ Copy.Post q v d 0 w x y
  edits : ∃ m, Writes u.mem m (physical (New.sp d + 64)) 64 ∧
    Writes m q.mem (physical (New.Return.output d)) 106
  gp : v.regs.get 3 = u.regs.get 3

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K) (p : Plan b)
include hc image access p

theorem finish (h : Ready b.ram s a limit child x d f)
    (locked : Locked b s t a limit child x d) (out : Dfs.Restored t u (d-240)) :
    ∃ v, Binary.path phys K cpu cfg Lock.returnPC (u.own cpu) finishRows Copy.exitPC (v.own cpu) ∧
      ∃ q, Finished u q v (Find.chosen a limit child) limit d ∧
        v.regs.get 9 = s.regs.get 9 ∧ v.regs.get 18 = s.regs.get 18 := by
  obtain ⟨w,_,⟨z,_,start,frame,walk⟩,cell,lock⟩ := locked
  have ready := Lock.fromCaller p h.toReady start frame walk cell h.depth
  have saved : Callee.Frame.Saved New.sizeBytes (New.sp d) z.regs w.mem := by
    rw [walk.mem]
    exact frame.saved
  obtain ⟨y,pack,packed⟩ := New.Pack.run cpu hc image access (New.Pack.fromDfs ready.layout lock out)
  obtain ⟨q,ret,returned⟩ := New.Return.run cpu hc image access
    (New.Return.fromPack p ready lock out packed start.stack saved)
  have link : jumpPc (z.regs.get 1) = Copy.entry := by rw [start.ra]; decide +kernel
  rw [link] at ret
  obtain ⟨v,call,entered⟩ := Copy.run cpu hc image access
    (Copy.fromCaller h.room start.stack packed returned)
  exact ⟨v,(pack.append ret).append call,q,⟨
    (entered.keeps 19 (by decide)).trans ((returned.regs 19 (by decide)).trans start.savedLimit),
    (entered.keeps 21 (by decide)).trans ((returned.regs 21 (by decide)).trans start.savedEnd),
    returned.object packed,⟨_,_,_,Copy.fromCaller h.room start.stack packed returned,entered⟩,
    ⟨_,packed.writes,returned.writes⟩,
    (entered.keeps 3 (by decide)).trans (returned.gp.trans (packed.keeps 3 (by decide)))⟩,
    (entered.keeps 9 (by decide)).trans ((returned.regs 9 (by decide)).trans (start.keeps 9 (by decide))),
    (entered.keeps 18 (by decide)).trans ((returned.regs 18 (by decide)).trans (start.keeps 18 (by decide)))⟩

end M0.Runtime.Kspace.Table.Cursor.Approach
