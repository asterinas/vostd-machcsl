import M0.DeviceTree.ISA.FeatureRun
import M0.Runtime.Reloc.Globals

/-! Only the ISA payload, its once flag, and the private stack can
change in the initializer. Use this footprint to transport the early
memory map and allocator inputs through the whole routine. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Feature
open Geometry View Report M0.Rust.PostFdt

def Stable (a : PAddr) (n : Nat) :=
  initStackPA.toNat+0x3f50 ≤ a.toNat ∧ IsaExit.Stable a n

instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by
  unfold Stable
  infer_instance

def Preserved (m t : Memory) : Prop :=
  ∀ {a n v}, Word m a n v → Stable a n → Word t a n v

variable {b : BootConfig} {s t u v : State} {m l : Memory} {pa : PAddr} {dt : File} {img : Image}

variable {masks : Masks}

theorem beforeExit (beginning : IsaBegin.Result s t) (loop : Result t u masks)
    {a n x} (w : Word s.mem a n x) (lo : initStackPA.toNat+0x3f50 ≤ a.toNat) :
    Word u.mem a n x :=
  loop.keep (beginning.keep w lo) (Nat.le_trans (by decide +kernel) lo)

theorem preserved (beginning : IsaBegin.Result s t) (loop : Result t u masks)
    (done : IsaExit.Done b u.mem v) : Preserved s.mem v.mem :=
  fun w ok => done.keep (beforeExit beginning loop w ok.1) ok.2

theorem Preserved.published (keep : Preserved m l) (pub : Discover.Published img pa dt m)
    (sep : View.separated m) (hi : Input.Tail.apPA.toNat ≤ pa.toNat) :
    Discover.Published img pa dt l := by
  have safe : Stable pa dt.size := by
    refine ⟨Nat.le_trans (by decide +kernel) hi,Or.inl (Nat.le_trans (by decide +kernel) hi),
      Or.inl (Nat.le_trans (by decide +kernel) hi)⟩
  exact ⟨Discover.asSpan (keep (Discover.asWord sep pub.file) safe),
    Discover.asSpan (keep (Discover.asWord sep pub.ro) (by change Stable initRoPA initRoSize; decide +kernel)),
    Discover.asSpan (keep (Discover.asWord sep pub.desc) (by change Stable globalPA 56; decide +kernel)),
    keep pub.flag (by decide +kernel)⟩

theorem Preserved.regions (keep : Preserved m l) (h : Report.Regions b m) : Report.Regions b l := by
  have all : ∀ j : Fin 6, let a := Report.info + 0x38 + BitVec.ofNat 64 (24 * j.val)
      Stable a 8 ∧ Stable (a+8) 8 ∧ Stable (a+16) 1 := by decide +kernel
  refine ⟨keep h.1 (by decide +kernel),fun j => ?_⟩
  obtain ⟨a,c,d⟩ := all j
  obtain ⟨start,size,tag⟩ := h.2 j
  exact ⟨keep start a,keep size c,keep tag d⟩

theorem beforeLog (keep : Preserved s.mem l)
    (start : Input.PublishedRegions b s) (init : Globals b s.mem)
    (space : Allocation.Space b l) (sp : v.regs.get 2 = KernelInit.linked.second)
    (gp : bootGP v.regs) (flag : Word l KernelInit.Isa.flagPA 4 2) :
    Selection.BeforeLog b ⟨v.regs,l⟩ := by
  obtain ⟨x,mx⟩ := init.max
  refine ⟨sp,gp,⟨space,keep init.lock ?_,keep start.status ?_,keep init.level ?_,
    keep.regions start.regions⟩,keep init.base ?_,keep init.len ?_,keep init.tree ?_,flag,
    keep init.serial ?_,keep init.custom ?_,keep init.sample ?_,keep init.state ?_,
    ⟨x,keep mx ?_⟩,keep init.ptr ?_,keep init.length ?_,keep init.empty ?_,keep init.offset ?_,
    keep init.mode ?_,keep init.id ?_,keep init.cmd ?_⟩
  all_goals decide +kernel

variable [platform : Board] {fw : Nat} {i : Input machine dt pa fw} {k n : Nat}

theorem source (old : i.AtExtension img k s) (init : Globals i.config s.mem)
    (beginning : IsaBegin.Result s t) (loop : Result t u masks)
    (run : program.run i.config.ram KA.cpus t n = some (stop,u)) : IsaExit.Source i.config u := by
  have shape := (Allocation.runShape run).trans beginning.shape
  refine ⟨old.space.transport shape,?_,loop.sp,loop.gp,
    beforeExit beginning loop init.level (by decide +kernel),
    beforeExit beginning loop init.isa (by decide +kernel),
    loop.keep beginning.saved (by decide +kernel)⟩
  unfold View.available
  rw [layout (shape.trans (Allocation.runShape old.reached))]
  exact ⟨_,List.mem_cons_self,Nat.le_refl _,Nat.le_refl _⟩

theorem reached (old : i.AtExtension img k s) (init : Globals i.config s.mem)
    (pub : Discover.Published img pa dt s.mem) (hi : Input.Tail.apPA.toNat ≤ pa.toNat)
    (run : program.run i.config.ram KA.extensionInit s n = some (Allocator.callPC,v))
    (keep : Preserved s.mem v.mem) (done : IsaExit.Done i.config m v) :
    Select.Reached KA.extensionInit pa dt img i.config s n := by
  obtain ⟨st,tail,eq,rel⟩ := restore
    ((Allocation.runShape run).trans (Allocation.runShape old.reached)) done.space.sep
    (keep.published pub old.space.sep hi)
  have rev := Select.reverse rel eq
  have held : Preserved s.mem (Select.mem st pa dt img tail) :=
    fun w ok => simulation.word rev (keep w ok)
  exact ⟨v,v.regs,st,tail,run,beforeLog (v := v) held old.report init (done.space.transport eq)
    done.sp done.gp (simulation.word rev done.flag),rfl,rel⟩

end Feature

end M0.Runtime.Reloc
