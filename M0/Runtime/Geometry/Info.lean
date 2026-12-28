import M0.Runtime.Geometry.Restore
import M0.Runtime.Geometry.Source
import M0.Memory.Regions.Normalize.Table

/-! EarlyBootInfo field stores and publication of the normalized
table. The stack object may have arbitrary bytes outside the array. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Info
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute
open private M0.Runtime.Geometry.Selection.smaller from M0.Runtime.Geometry.Source

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

def localPA := KA.stackTop - 0x3180
def stack (xs : Bytes) : Span := ⟨localPA,Copy.infoSize,xs⟩
def task := Move.Site.publish.call
def Stable (a : PAddr) (n : Nat) :=
  apart localPA Copy.infoSize a n ∧ apart Report.info Copy.infoSize a n
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable apart; infer_instance

variable {b : BootConfig} {m : Memory} {r : RegMap}

private theorem overlap {vs xs : Bytes} {rs : List Region} (fits : rs.length ≤ 512)
    (sep : View.separated m)
    (h : hasSpan m (stack vs)) (t : hasSpan m (Geometry.Normalize.outputSpan xs))
    (enc : encodes xs rs) (r : RegMap) :
    encodes (Early.slice (Publish.fields r vs) 0x38) rs := by
  obtain ⟨f,hf⟩ := exists_bytes sep
  obtain ⟨d,hd,hs⟩ := h
  obtain ⟨e,he,ht⟩ := t
  have s : spanFits (stack vs) f := Subspan.fits hs (hf d hd)
  have u : spanFits (Geometry.Normalize.outputSpan xs) f := Subspan.fits ht (hf e he)
  have off : (phys Collect.output).toNat = localPA.toNat + 0x38 := by decide +kernel
  apply transferFor fits enc
  intro i hi
  have q := s (0x38 + i) (by change 0x38 + i < 0x3070; omega)
  have p := u i hi
  simp only [stack,Geometry.Normalize.outputSpan,off,Nat.add_assoc] at p q
  exact (p.trans q.symm).trans (Publish.payload r vs (0x38 + i) (by omega) (by omega)).symm

private theorem prepareSites : program.flatten [Publish.start] = some Publish.prepare := by kernel_rfl

private theorem prepare (p : Plan b allowHigh) (sep : View.separated m) (hr : Publish.ready r)
    (xs : Bytes) (has : hasSpan m (stack xs)) :
    ∃ u : Memory, program.run b.ram Publish.start ⟨r,m⟩ 1 = some (Copy.entry,⟨Publish.call r,u⟩) ∧
      hasSpan u (stack (Publish.fields r xs)) ∧
      ∀ {a n v}, Report.Word m a n v → apart localPA Copy.infoSize a n → Report.Word u a n v := by
  have exec := Publish.check r xs
  rw [Publish.init_eq r hr] at exec
  have sub : Submem [stack xs] m := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact has
  have ss : View.separated [stack xs] := by simp [View.separated]
  have bk : View.backed imageBank [stack xs] := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    change imageBank.base ≤ localPA.toNat ∧ localPA.toNat + Copy.infoSize ≤ imageBank.limit
    decide +kernel
  have raw := View.sites_bank (Return.backing p.image bk) exec
  have route := Replay.Program.of_sites prepareSites raw
  obtain ⟨⟨q,u⟩,run,rel,fr,_⟩ :=
    View.run (s := ⟨r,[stack xs]⟩) (t := ⟨r,m⟩) ⟨rfl,relate ss sep sub⟩ route
  have eq : Publish.call r = q := rel.1
  subst q
  refine ⟨u,run,M0.Runtime.Geometry.Normalize.output rel.2 List.mem_cons_self,?_⟩
  intro a n v h free
  apply fr _ h
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact free

structure Result (rs : List Region) (m : Memory) (t : State) : Prop where
  stack : t.regs.get 2 = Publish.stack
  info : t.regs.get 8 = Copy.infoDst
  flag : t.regs.get 9 = Publish.flag
  gp : bootGP t.regs
  regions : Metadata.PublishedTable t.mem rs
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

theorem runFor {rs : List Region} (fits : rs.length ≤ 512) (p : Plan b allowHigh)
    (sep : View.separated m) (hi : View.available m Geometry.Normalize.high)
    (dest : View.available m ⟨Report.info.toNat,Copy.infoSize⟩)
    (hr : Publish.ready r) (gp : bootGP r)
    (table : ∃ xs, hasSpan m (Geometry.Normalize.outputSpan xs) ∧ encodes xs rs) :
    ∃ t, program.run b.ram Publish.start ⟨r,m⟩ 1560 = some (Copy.infoRet,t) ∧ Result rs m t := by
  obtain ⟨xs,hx,enc⟩ := table
  have localSpace : View.available m ⟨localPA.toNat,Copy.infoSize⟩ :=
    Buffers.inside hi (by unfold Interval.inside; decide +kernel)
  obtain ⟨vs,hv⟩ := View.take (base := localPA) localSpace
  have fields := overlap fits sep hv hx enc r
  obtain ⟨u,first,src,keep⟩ := prepare p sep hr vs hv
  have shape : u.map area = m.map area := runShape first
  have sep' : View.separated u := by unfold View.separated; rw [shape]; exact sep
  have space : task.Space u := by
    unfold Move.Call.Space View.available
    rw [shape]
    exact ⟨localSpace,dest⟩
  have args : task.Args (Publish.call r) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,copy,hs,k,w⟩ := Move.Site.publish.run p (space.cells Move.Site.publish.valid) args
  have trace := Allocation.transfer first copy
  have sh : t.mem.map area = m.map area := runShape trace
  have st : View.separated t.mem := by unfold View.separated; rw [sh]; exact sep
  have dst : hasSpan t.mem ⟨Report.info,Copy.infoSize,Publish.fields r vs⟩ :=
    w.hasSpan (xs := Publish.fields r vs) Move.Site.publish.valid sep' space (runShape copy) src
  have inc := M0.Runtime.Geometry.Selection.smaller dst
  refine ⟨t,trace,hs,k 8 (by decide),k 9 (by decide),(k 3 (by decide)).trans gp,
    (Metadata.publishedTable_iff st inc fits).mpr fields,sh,?_⟩
  intro a n v h free
  exact w.keep (keep h free.1) free.2

abbrev Done (b : BootConfig) := Result (layoutFor b).regions

theorem run (p : Plan b allowHigh) (sep : View.separated m) (hi : View.available m Geometry.Normalize.high)
    (dest : View.available m ⟨Report.info.toNat,Copy.infoSize⟩)
    (hr : Publish.ready r) (gp : bootGP r)
    (table : ∃ xs, hasSpan m (Geometry.Normalize.outputSpan xs) ∧ encodes xs (layoutFor b).regions) :
    ∃ t, program.run b.ram Publish.start ⟨r,m⟩ 1560 = some (Copy.infoRet,t) ∧ Done b m t :=
  runFor (by change 6 ≤ 512; decide) p sep hi dest hr gp table

end M0.Runtime.Geometry.Info
