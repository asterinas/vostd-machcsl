import M0.Runtime.Geometry.ParseMemory

/-! Before FDT memory discovery and after initramfs processing. The
parser keeps its return frame intact while constructing the table.
Only stack extents are required for its transient buffers. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Parser
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Rust.PostFdt

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

abbrev Frame := Bridge.Saved

private theorem frame {m t : Memory} {stable : PAddr → Nat → Prop}
    (h : Frame m) (shape : t.map area = m.map area)
    (keep : ∀ {a n v}, Report.Word m a n v → stable a n → Report.Word t a n v)
    (link : stable (Return.slot savePA 64) 8)
    (info : stable (Return.slot savePA 56) 8)
    (caller : stable (Return.slot Publish.outerPA 8) 8)
    (status : stable earlyPA 4)
    (links : Return.Links t) : Frame t := by
  refine ⟨?_,?_,?_,links,?_,?_,keep h.saved.status status,keep h.saved.link link,
    keep h.saved.info info,keep h.saved.caller caller⟩
  all_goals unfold View.available; rw [shape]
  · exact h.lo
  · exact h.hi
  · exact h.dest
  · exact h.saved.space
  exact h.saved.outer

variable {b : BootConfig} {s : State}

structure Start (b : BootConfig) (s : State) : Prop extends ParseCall.Source b s where
  dest : View.available s.mem ⟨Report.info.toNat,Copy.infoSize⟩
  saved : Release.Source s.mem
  flag : Report.Word s.mem oncePA 4 2

def Stable (a : PAddr) (n : Nat) := Parse.Outside a n ∧ ParseMemory.Stable a n
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

structure Ready (b : BootConfig) (m : Memory) (t : State) : Prop where
  args : Reserved.known t.regs ParseMemory.final = true
  dtb : t.regs.get 8 = b.dtb
  addr : t.regs.get 19 = b.dtb
  gp : bootGP t.regs
  saved : Report.Word t.mem CollectEnd.saved 8 b.dtb
  count : Report.Word t.mem Search.gapPA 8 0
  frame : Frame t.mem
  sep : View.separated t.mem
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

theorem enter (p : Plan b allowHigh) (h : Start b s) :
    ∃ t, program.run b.ram Args.returnPC s 2063 = some (KA.fdtMemory,t) ∧ Ready b s.mem t := by
  obtain ⟨u,left,d⟩ := ParseCall.run p h.toSource
  have lo : View.available u.mem Buffers.deep := by unfold View.available; rw [d.shape]; exact h.lo
  have sep : View.separated u.mem := by unfold View.separated; rw [d.shape]; exact h.sep
  obtain ⟨t,right,r⟩ := ParseMemory.run p d.ready lo sep (d.keep h.flag (by decide +kernel))
  have shape := r.shape.trans d.shape
  have keep {a n v} (w : Report.Word s.mem a n v) (k : Stable a n) : Report.Word t.mem a n v :=
    r.keep (d.keep w k.1) k.2
  refine ⟨t,transfer left right,r.regs,r.dtb,r.addr,r.gp,r.saved,r.count,?_,
    by unfold View.separated; rw [shape]; exact h.sep,shape,keep⟩
  refine ⟨?_,?_,?_,?_,?_,?_,keep h.saved.status (by decide +kernel),
    keep h.saved.link (by decide +kernel),keep h.saved.info (by decide +kernel),
    keep h.saved.caller (by decide +kernel)⟩
  · unfold View.available; rw [shape]; exact h.lo
  · unfold View.available; rw [shape]; exact h.hi
  · unfold View.available; rw [shape]; exact h.dest
  · exact ⟨r.keep d.links.ra (by decide +kernel),r.keep d.links.info (by decide +kernel),
      r.keep d.links.flag (by decide +kernel),r.keep d.links.tail (by decide +kernel)⟩
  · unfold View.available; rw [shape]; exact h.saved.space
  unfold View.available; rw [shape]; exact h.saved.outer

theorem prepare (p : Plan b allowHigh) (sizeBound : b.dtbBytes < 2^32)
    (h : CollectEnd.Source b s) (f : Frame s.mem) :
    ∃ u, program.run b.ram CollectEnd.pc s 3 = some (base,u) ∧
      Alignment.Source b u ∧ Frame u.mem ∧
      (∀ {a n v}, Report.Word s.mem a n v → Bridge.Stable a n → Report.Word u.mem a n v) := by
  obtain ⟨u,left,d⟩ := CollectEnd.run p sizeBound h
  have links : Return.Links u.mem :=
    ⟨d.keep f.links.ra (by decide +kernel),d.keep f.links.info (by decide +kernel),
     d.keep f.links.flag (by decide +kernel),d.keep f.links.tail (by decide +kernel)⟩
  have g := frame (stable := CollectEnd.Stable) f d.shape d.keep (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) links
  have sep : View.separated u.mem := by unfold View.separated; rw [d.shape]; exact h.sep
  have a : Alignment.Source b u := ⟨sep,
    Buffers.inside g.lo (by unfold Interval.inside; decide +kernel),
    Buffers.inside g.lo (by unfold Interval.inside; decide +kernel),d.count,d.regs,d.gp,d.rows⟩
  refine ⟨u,left,a,g,?_⟩
  intro a n v old free
  have x := free.1.1 ⟨(phys destination).toNat,0x3000⟩ (by decide +kernel)
  have y := free.1.1 ⟨Search.gapPA.toNat,0xf0⟩ (by decide +kernel)
  have z : (phys destination).toNat + 0x3000 = Search.gapPA.toNat := by decide +kernel
  simp only [Interval.apart] at x y
  by_cases edge : n = 0 ∧ a.toNat = Search.gapPA.toNat
  · obtain ⟨rfl,eq⟩ := edge
    have ha : a = Search.gapPA := BitVec.eq_of_toNat_eq eq
    subst a
    obtain ⟨w,hw⟩ := hasInside (a := Search.gapPA) (n := 0) g.lo
      (by unfold Interval.inside; decide +kernel)
    have hv : w = v := by apply BitVec.eq_of_toNat_eq; omega
    exact hv ▸ hw
  apply d.keep old
  simp only [CollectEnd.Stable,CollectEnd.table,Interval.apart]
  omega

theorem finish (p : Plan b allowHigh) (sizeBound : b.dtbBytes < 2^32)
    (h : CollectEnd.Source b s) (f : Frame s.mem) :
    ∃ t, program.run b.ram CollectEnd.pc s 5386 = some (KA.extensionInit,t) ∧
      Bridge.Done b s.mem t := by
  obtain ⟨u,left,a,g,keep⟩ := prepare p sizeBound h f
  obtain ⟨t,right,e⟩ := Bridge.run p ⟨a,g.lo,g.hi,g.dest,g.links,g.saved⟩
  exact ⟨t,transfer left right,e.stack,e.link,e.gp,e.info,e.caller,e.outer,e.status,e.regions,
    e.shape.trans (runShape left),fun old free => e.keep (keep old free) free⟩

end M0.Runtime.Geometry.Parser
