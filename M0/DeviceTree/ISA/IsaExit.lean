import M0.DeviceTree.ISA.IsaExitStore

/-! From the logging check after the ISA probe through publication
and the split-stack epilogue, up to the allocator call. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc.IsaExit
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open M0.Runtime.Allocation M0.Runtime.Report

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {b : BootConfig} {s t : State} {m : Memory}

private theorem unique {a : PAddr} {x y : PAddr} (hx : Word m a 8 x) (hy : Word m a 8 y) :
    x = y := (Prod.mk.inj (Option.some.inj (hx.symm.trans hy))).1

theorem run (p : Plan b allowHigh) (h : Source b s) :
    ∃ t, program.run b.ram pc s 9 = some (Allocator.callPC,t) ∧ Done b s.mem t := by
  obtain ⟨q,x,y,enter,gp,ready,hx,hy⟩ := load p h
  obtain ⟨u,store,out⟩ := publish p ready gp h.space h.stack h.flag
  have shape : u.mem.map View.area = s.mem.map View.area :=
    runShape (s := ⟨q,s.mem⟩) store
  have space := h.space.transport shape
  have ra := out.keep h.ra (by decide +kernel)
  obtain ⟨r,leave,sp,gp'⟩ := restore p space out.sp out.gp ra
  refine ⟨⟨r,u.mem⟩,transfer enter (transfer store leave),sp,gp',out.flag,shape,space,out.keep,?_,?_⟩
  · intro z hz
    rw [unique hz hx]
    exact out.low
  intro z hz
  rw [unique hz hy]
  exact out.high

theorem Done.bits (h : Done b m t) (l : Word m lo 8 KernelInit.Isa.low)
    (u : Word m hi 8 KernelInit.Isa.high) :
    Word t.mem payload 8 KernelInit.Isa.low ∧ Word t.mem (payload+8) 8 KernelInit.Isa.high :=
  ⟨h.low l,h.high u⟩

end M0.Runtime.Reloc.IsaExit
