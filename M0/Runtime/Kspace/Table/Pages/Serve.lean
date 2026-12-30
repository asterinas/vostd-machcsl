import M0.Runtime.Kspace.Table.Pages.Pop
import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Link
import M0.Runtime.Kspace.Table.AllocEntry.Link

/-! The callback can consume any nonempty sequence of cached pages.
The incoming entry index and descriptor level do not choose the page.
The remainder is ready for the next iteration of the same loop. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open AllocEntry
variable {l : BitVec 8}

structure Served (b : BootConfig) (s t : State) (d : Nat) (xs : List PAddr) (a old : PAddr)
    (l : BitVec 8) : Prop where
  post : Cache.Request.Post s t d xs a old
  input : Claimed.Input b t a d l
  rest : Pages b t.mem xs (old-4096)
  debit : (old-4096).toNat + 4096 = old.toNat

namespace Pages

theorem request (h : Pages b s.mem xs old)
    (room : AllocEntry.Room d) (low : 48 ≤ d) (space : Walk.StackSpace s.mem)
    (gp : s.regs.get 3 = KA.cpuLocal) (call : AllocEntry.Called u s d l) :
    Cache.Request.Ready s d xs old :=
  ⟨call.request.1,call.request.2,call.stack,gp,
    ⟨room.aligned,low,Nat.le_trans (Nat.le_add_right d _) room.upper⟩,space,h.stock⟩

theorem served (h : Pages b s.mem (xs ++ [a]) old) (p : Plan b)
    (room : AllocEntry.Room d) (call : AllocEntry.Called u s d l)
    (ready : Cache.Request.Ready s d (xs ++ [a]) old)
    (out : Cache.Request.Post s t d xs a old) : Served b s t d xs a old l := by
  obtain ⟨rest,frame,cell⟩ := h.pop p ready.room out
  exact ⟨out,⟨(out.kept 2 (by decide)).trans call.stack,out.tag,out.payload,
    (out.kept 21 (by decide)).trans call.level,fun hit => out.shape.has (ready.space hit),
    frame,rest.bounds,.ofCell cell,room⟩,rest,h.debit.1⟩

theorem serve [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (h : Pages b s.mem (xs ++ [a]) old)
    (room : AllocEntry.Room d) (low : 48 ≤ d) (space : Walk.StackSpace s.mem)
    (gp : s.regs.get 3 = KA.cpuLocal) (call : AllocEntry.Called u s d l) :
    ∃ t, Binary.path phys K cpu cfg Next.allocator (s.own cpu) Cache.Request.rows
      AllocEntry.allocReturn (t.own cpu) ∧ Served b s t d xs a old l := by
  have ready := h.request room low space gp call
  obtain ⟨t,path,out⟩ := Cache.Request.run cpu hc image access ready
  rw [call.ret,show jumpPc AllocEntry.allocReturn = AllocEntry.allocReturn by decide +kernel] at path
  exact ⟨t,path,h.served p room call ready out⟩

end Pages
end M0.Runtime.Kspace.Table
