import M0.Runtime.Geometry.Extension

/-! Dispatcher from the three collected records to CPU extension
initialization. The layout proof determines the aligned and merged
records. Every untouched word of the caller is framed through. -/

namespace M0.Runtime.Geometry.Bridge
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Rust.PostFdt

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

def Stable (a : PAddr) (n : Nat) :=
  Geometry.Normalize.Outside a n ∧ Info.Stable a n ∧ Release.Stable a n ∧ Extension.Stable a n
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

structure Source (b : BootConfig) (s : State) : Prop where
  collected : Alignment.Source b s
  lo : View.available s.mem Buffers.deep
  hi : View.available s.mem Geometry.Normalize.high
  dest : View.available s.mem ⟨Report.info.toNat,Copy.infoSize⟩
  links : Return.Links s.mem
  saved : Release.Source s.mem

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  stack : t.regs.get 2 = KernelInit.linked.second
  link : t.regs.get 1 = KA.ostdInit + 0x12
  gp : bootGP t.regs
  info : t.regs.get 10 = Copy.infoDst
  caller : Report.Word t.mem (Extension.low+24) 8 (KA.startKernel+0xc)
  outer : Report.Word t.mem (Publish.outerPA+8) 8 (KA.riscv_boot+0x18a)
  status : Report.Word t.mem earlyPA 4 2
  regions : Report.Regions b t.mem
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

variable {b : BootConfig} {m : Memory} {s t : State}

private theorem links (h : Return.Links m) (d : Geometry.Normalize.Done b m s) :
    Return.Links s.mem := by
  exact ⟨d.keep h.ra (by decide +kernel),d.keep h.info (by decide +kernel),
    d.keep h.flag (by decide +kernel),d.keep h.tail (by decide +kernel)⟩

private theorem release (h : Release.Source m) (d : Geometry.Normalize.Done b m s)
    (i : Info.Done b s.mem t) : Release.Source t.mem := by
  have sh := i.shape.trans d.shape
  refine ⟨?_,?_,i.keep (d.keep h.status ?_) ?_,i.keep (d.keep h.link ?_) ?_,
    i.keep (d.keep h.info ?_) ?_,i.keep (d.keep h.caller ?_) ?_⟩
  · unfold View.available; rw [sh]; exact h.space
  · unfold View.available; rw [sh]; exact h.outer
  all_goals decide +kernel

private theorem regions (h : Report.Regions b m) (r : Release.Done m s)
    (e : Extension.Done s.mem t) : Report.Regions b t.mem := by
  have all : ∀ i : Fin 6, let a := Report.info + 0x38 + BitVec.ofNat 64 (24 * i.val)
      Release.Stable a 8 ∧ Extension.Stable a 8 ∧ Release.Stable (a+8) 8 ∧
      Extension.Stable (a+8) 8 ∧ Release.Stable (a+16) 1 ∧ Extension.Stable (a+16) 1 :=
    by decide +kernel
  refine ⟨e.keep (r.keep h.1 (by decide +kernel)) (by decide +kernel),fun i => ?_⟩
  obtain ⟨a,c,d,f,g,j⟩ := all i
  obtain ⟨start,size,tag⟩ := h.2 i
  exact ⟨e.keep (r.keep start a) c,e.keep (r.keep size d) f,e.keep (r.keep tag g) j⟩

theorem run (p : Plan b) (h : Source b s) :
    ∃ t, program.run b.ram base s 5383 = some (KA.extensionInit,t) ∧ Done b s.mem t := by
  obtain ⟨u,left,out⟩ := Geometry.Normalize.execute p h.collected h.lo h.hi
  have lo : View.available u.mem Buffers.deep := by unfold View.available; rw [out.shape]; exact h.lo
  have hi : View.available u.mem Geometry.Normalize.high := by
    unfold View.available; rw [out.shape]; exact h.hi
  have sep : View.separated u.mem := by
    unfold View.separated; rw [out.shape]; exact h.collected.sep
  have dest : View.available u.mem ⟨Report.info.toNat,Copy.infoSize⟩ := by
    unfold View.available; rw [out.shape]; exact h.dest
  obtain ⟨q,restore,ready,gp⟩ := Return.run p sep lo hi out.stack out.ra (links h.links out)
  obtain ⟨x,copy,info⟩ := Info.run p sep hi dest ready (gp.trans out.gp) out.table
  have src := release h.saved out info
  have sx : View.separated x.mem := by unfold View.separated; rw [info.shape]; exact sep
  obtain ⟨v,publish,done⟩ := Release.run p sx info src
  have sv : View.separated v.mem := by unfold View.separated; rw [done.shape]; exact sx
  obtain ⟨z,enter,ext⟩ := Extension.run p sv done
    (by unfold View.available; rw [done.shape]; exact src.space)
    (by unfold View.available; rw [done.shape]; exact src.outer)
  have trace := Allocation.transfer left (Allocation.transfer restore
    (Allocation.transfer copy (Allocation.transfer publish enter)))
  refine ⟨z,trace,ext.stack,ext.link,ext.gp,ext.info,ext.caller,ext.outer,
    ext.keep done.status (by decide +kernel),regions info.regions done ext,runShape trace,?_⟩
  intro a n v old free
  exact ext.keep (done.keep (info.keep (out.keep old free.1) free.2.1) free.2.2.1) free.2.2.2

end M0.Runtime.Geometry.Bridge
