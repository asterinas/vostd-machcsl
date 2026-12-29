import M0.Runtime.FrameAllocator.Choose.Proof

/-! Instantiate the table lookup from an ELF snapshot and the
read-only rodata, independently of the concrete start and length. -/
namespace M0.Runtime.FrameAllocator.Choose
open MachCSL M0.Early M0.Mapped Allocation Metadata Iris

variable {img : Image} {s : State} {lo bytes : PAddr} {first : Bool}

theorem ready (loop : Split.Loop s first lo bytes) (range : Buddy.Range lo bytes)
    (ok : Buddy.ImageOK img) (ro : ReadOnly img s.mem) : Ready s first lo bytes :=
  ⟨loop,range,fun ne => ⟨_,Buddy.lookup ok ro ne⟩⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s first lo bytes) :
    (contract cpu s first lo bytes).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (execute h)

end M0.Runtime.FrameAllocator.Choose
