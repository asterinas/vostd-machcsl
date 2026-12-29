import M0.Runtime.Metadata.Borrow.Choose.Proof
import M0.Runtime.Metadata.Borrow.Reserve.Link
import M0.Runtime.Metadata.Borrow.Setup.Link

/-! The alignment and both limits are read from the allocator state that
the caller already owns. A failed page request has a concrete exit PC. -/
namespace M0.Runtime.Metadata.Borrow.Choose
open MachCSL M0.Early M0.Mapped Pools Allocation Iris
open Reserve (Level)
open FrameMeta (metaSP)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 950000

variable {b : BootConfig} {r : FreeRAM} {c : Cursors} {s t u v w x : State}

theorem fromFields {f : CallFrame} (active : x.regs.get 21 = KA.allocator)
    (mask : Read imageBank x.mem (x.regs.get 2+96) 8 4095)
    (fields : Fields b x.mem c.low.tail 1 c.high.tail f) (supply : Captured.Supply b c r) :
    Ready x c := by
  refine ⟨active,mask,⟨⟨by decide +kernel,fields.cursor⟩,?_,supply.roundLow⟩,
    ⟨⟨by decide +kernel,fields.last⟩,?_,supply.roundHigh⟩⟩
  · rw [supply.low]
    exact ⟨by decide +kernel,fields.limit⟩
  rw [supply.high]
  exact ⟨by decide +kernel,fields.high⟩

theorem afterReserve {n basePtr startPtr start root base : PAddr}
    (sp : s.regs.get 2 = metaSP + (-224)) (capt : Capture.Post s t n)
    (setup : Setup.Post t u basePtr startPtr) (index : Index.Post u v start root)
    (lookup : Lookup.Post v w base 0) (lock : Reserve.Post w x)
    (fields : Fields b w.mem c.low.tail 0 c.high.tail metaFrame) (supply : Captured.Supply b c r) :
    Ready x c := by
  apply fromFields lock.allocator _ (lock.fields fields) supply
  have mask := setup.saved (t.regs.get 2+96,4095) (List.mem_of_getElem? (i := 3) rfl)
  have ptr : x.regs.get 2 = t.regs.get 2 := by rw [lock.regs,lookup.regs,index.regs,setup.regs]; rfl
  have saved : Read imageBank w.mem (t.regs.get 2+96) 8 4095 := by
    rw [lookup.mem,index.mem]
    exact mask
  rw [ptr]
  refine ⟨saved.1,lock.writes.keep saved.2 ?_⟩
  have pos : t.regs.get 2 = metaSP + (-224) := by rw [capt.regs]; exact sp
  rw [pos]
  decide +kernel

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s c) (l : Level := .root) :
    (contract (GF := GF) cpu s c l).Valid phys K cpu cfg :=
  Replay.Program.embedTransition
    (Segment.valid (post := fun t => Post s t c) cpu hc bank access (run l h)) (covered l c)

end M0.Runtime.Metadata.Borrow.Choose
