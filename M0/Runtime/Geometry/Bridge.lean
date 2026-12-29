import M0.Runtime.Geometry.Extension

/-! Dispatch from the normalized table to CPU extension initialization.
The same publication and lock-release path works for arbitrary tables
that fit in the array. The boot path supplies the six-row instance. -/

variable {allowHigh : Bool}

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

structure Saved (m : Memory) : Prop where
  lo : View.available m Buffers.deep
  hi : View.available m Geometry.Normalize.high
  dest : View.available m ⟨Report.info.toNat,Copy.infoSize⟩
  links : Return.Links m
  saved : Release.Source m

structure Returned (rs : List Region) (m : Memory) (t : State) : Prop where
  stack : t.regs.get 2 = KernelInit.linked.second
  link : t.regs.get 1 = (rv_pc% KA.ostdInit [6])
  gp : bootGP t.regs
  info : t.regs.get 10 = Copy.infoDst
  caller : Report.Word t.mem (Extension.low+24) 8 (rv_pc% KA.startKernel [4])
  outer : Report.Word t.mem (Publish.outerPA+8) 8 (rv_pc% KA.riscv_boot [125])
  status : Report.Word t.mem earlyPA 4 2
  regions : Metadata.PublishedTable t.mem rs
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

abbrev Done (b : BootConfig) := Returned (layoutFor b).regions

variable {rs : List Region} {b : BootConfig} {m : Memory} {s t : State}

private theorem links (h : Return.Links m) (d : Geometry.Normalize.Completed rs m s) :
    Return.Links s.mem := by
  exact ⟨d.keep h.ra (by decide +kernel),d.keep h.info (by decide +kernel),
    d.keep h.flag (by decide +kernel),d.keep h.tail (by decide +kernel)⟩

private theorem release (h : Release.Source m) (d : Geometry.Normalize.Completed rs m s)
    (i : Info.Result rs s.mem t) : Release.Source t.mem := by
  have sh := i.shape.trans d.shape
  refine ⟨?_,?_,i.keep (d.keep h.status ?_) ?_,i.keep (d.keep h.link ?_) ?_,
    i.keep (d.keep h.info ?_) ?_,i.keep (d.keep h.caller ?_) ?_⟩
  · unfold View.available; rw [sh]; exact h.space
  · unfold View.available; rw [sh]; exact h.outer
  all_goals decide +kernel

private theorem stable {a : PAddr} {n : Nat} (lo : Report.info.toNat ≤ a.toNat)
    (hi : a.toNat + n ≤ Report.info.toNat + 0x3040) :
    Release.Stable a n ∧ Extension.Stable a n := by
  have h : Release.Stable Report.info 0x3040 ∧ Extension.Stable Report.info 0x3040 :=
    by decide +kernel
  constructor
  · intro x hx
    have bound := h.1 x hx
    simp only [Interval.apart] at bound ⊢
    omega
  intro x hx
  have bound := h.2 x hx
  simp only [Interval.apart] at bound ⊢
  omega

private theorem regions (fit : rs.length ≤ 512) (h : Metadata.PublishedTable m rs)
    (r : Release.Done m s) (e : Extension.Done s.mem t) : Metadata.PublishedTable t.mem rs := by
  refine ⟨e.keep (r.keep h.1 (by decide +kernel)) (by decide +kernel),fun i => ?_⟩
  let a := Report.info + 0x38 + BitVec.ofNat 64 (24 * i.val)
  have hb : Report.info.toNat < 2^32 := by decide +kernel
  have ha : a.toNat = Report.info.toNat + 0x38 + 24 * i.val := by
    simp only [a,BitVec.toNat_add,BitVec.toNat_ofNat,show (0x38 : PAddr).toNat = 56 by rfl]
    omega
  have hi : (a+8).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add,show (8 : PAddr).toNat = 8 by rfl]; omega
  have hj : (a+16).toNat = a.toNat + 16 := by
    rw [BitVec.toNat_add,show (16 : PAddr).toNat = 16 by rfl]; omega
  obtain ⟨aa,ab⟩ := stable (a := a) (n := 8) (by omega) (by omega)
  obtain ⟨ba,bb⟩ := stable (a := a+8) (n := 8) (by omega) (by omega)
  obtain ⟨ca,cb⟩ := stable (a := a+16) (n := 1) (by omega) (by omega)
  obtain ⟨start,size,tag⟩ := h.2 i
  exact ⟨e.keep (r.keep start aa) ab,e.keep (r.keep size ba) bb,e.keep (r.keep tag ca) cb⟩

theorem handoff {u : State} (p : Plan b allowHigh) (fit : rs.length ≤ 512)
    (sep₀ : View.separated m) (h : Saved m) (out : Geometry.Normalize.Completed rs m u) :
    ∃ t, program.run b.ram afterMerge u 1567 = some (KA.extensionInit,t) ∧ Returned rs m t := by
  have lo : View.available u.mem Buffers.deep := by unfold View.available; rw [out.shape]; exact h.lo
  have hi : View.available u.mem Geometry.Normalize.high := by
    unfold View.available; rw [out.shape]; exact h.hi
  have sep : View.separated u.mem := by
    unfold View.separated; rw [out.shape]; exact sep₀
  have dest : View.available u.mem ⟨Report.info.toNat,Copy.infoSize⟩ := by
    unfold View.available; rw [out.shape]; exact h.dest
  obtain ⟨q,restore,ready,gp⟩ := Return.run p sep lo hi out.stack out.ra (links h.links out)
  obtain ⟨x,copy,info⟩ := Info.runFor fit p sep hi dest ready (gp.trans out.gp) out.table
  have src := release h.saved out info
  have sx : View.separated x.mem := by unfold View.separated; rw [info.shape]; exact sep
  obtain ⟨v,publish,done⟩ := Release.run p sx info src
  have sv : View.separated v.mem := by unfold View.separated; rw [done.shape]; exact sx
  obtain ⟨z,enter,ext⟩ := Extension.run p sv done
    (by unfold View.available; rw [done.shape]; exact src.space)
    (by unfold View.available; rw [done.shape]; exact src.outer)
  have trace := Allocation.transfer restore (Allocation.transfer copy (Allocation.transfer publish enter))
  refine ⟨z,trace,ext.stack,ext.link,ext.gp,ext.info,ext.caller,ext.outer,
    ext.keep done.status (by decide +kernel),regions fit info.regions done ext,(runShape trace).trans out.shape,?_⟩
  intro a n v old free
  exact ext.keep (done.keep (info.keep (out.keep old free.1) free.2.1) free.2.2.1) free.2.2.2

theorem run (p : Plan b allowHigh) (h : Source b s) :
    ∃ t, program.run b.ram base s 5383 = some (KA.extensionInit,t) ∧ Done b s.mem t := by
  obtain ⟨u,left,out⟩ := Geometry.Normalize.execute p h.collected h.lo h.hi
  have saved : Saved s.mem := ⟨h.lo,h.hi,h.dest,h.links,h.saved⟩
  obtain ⟨t,trace,done⟩ := handoff p (by change 6 ≤ 512; decide) h.collected.sep saved out
  exact ⟨t,Allocation.transfer left trace,done⟩

end M0.Runtime.Geometry.Bridge
