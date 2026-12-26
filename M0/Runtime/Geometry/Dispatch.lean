import M0.Runtime.Geometry.Source
import Batteries.Tactic.OpenPrivate

/-! Lift the allocator call to the actual split boot memory, expose
the published allocator fields and preserve all unrelated words. -/

namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open private callRaw executeHeld backing claim atomic from M0.Runtime.Geometry.Publish

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

theorem sameArea (xs d vs : Bytes) : (work xs d vs).map View.area = footprint := by rfl

theorem dispatch {b : BootConfig} (v : (layoutFor b).Valid) (prefer : Prefer (layoutFor b))
    (top : b.ram.limit < 2^32) (r : RegMap) (xs d vs : Bytes) {m : Memory}
    (sp : r.get 2 = KernelInit.linked.second) (gp : bootGP r)
    (rel : Aligned.Rel (work xs d vs) m)
    (enc : encodes (slice vs 0x38) (layoutFor b).regions) :
    ∃ t small, program.run b.ram Allocator.callPC ⟨r,m⟩ 42 = some (Allocator.retPC,t) ∧
      bootGP t.regs ∧ Allocator.inspect (layoutFor b) ⟨t.regs,small⟩ = some (Allocator.tableMem vs) ∧
      Aligned.Rel small t.mem ∧ View.Frame (work xs d vs) m t.mem ∧ t.mem.map View.area = m.map View.area := by
  obtain ⟨q,ys,enter,sp',ha,hv,ret⟩ := callRaw r xs d vs sp
  obtain ⟨u,raw,post⟩ := executeHeld v prefer top q ys d vs sp' ha hv ret enc
  have gp1 := Early.run_preserves (k := 3) (by decide +kernel) enter
  have gp2 := Early.run_preserves (k := 3) (by decide +kernel) raw
  have gp3 : bootGP u.regs := gp2.trans ((show q.get 3 = r.get 3 from gp1).trans gp)
  have a := View.sites_bank (backing (m := work xs d vs) v rfl rfl (sameArea xs d vs)) enter
  have w := claim ys d vs
  have sh : (held ys d vs).map View.area = footprint := (View.shape w).trans (sameArea ys d vs)
  have c := View.sites_bank (backing v rfl rfl sh) raw
  obtain ⟨m1,out1,h1,fr1,_,dom1⟩ := Aligned.run (s := ⟨r,work xs d vs⟩) rel a
  obtain ⟨m2,out2,h2⟩ := Aligned.access (a := Allocator.lockPA) (n := 4) h1 (by decide +kernel) w
  obtain ⟨m3,out3,h3,fr3,_,dom3⟩ := Aligned.run (s := ⟨q.set 11 0,held ys d vs⟩) h2 c
  have first := Replay.Program.of_sites callSites out1
  have second := atomic ha hv b.ram out2
  have third := Replay.Program.of_sites selectSites out3
  rw [selectCount] at third
  refine ⟨⟨u.regs,m3⟩,u.mem,Allocation.transfer first (Allocation.first second third),gp3,post,h3,
    ?_,dom3.trans ((View.shape out2).trans dom1)⟩
  intro a n z outside old
  have away := outside
  unfold View.outside at away
  rw [sameArea] at away
  have outside' : View.outside (held ys d vs) a n := by
    unfold View.outside
    rw [sh]
    exact away
  have awayLock : View.outside (work ys d vs) a n := by
    unfold View.outside
    rw [sameArea]
    exact away
  exact fr3 outside' (View.keep out2 (fr1 outside old) (View.outside_access w awayLock))


open M0.Rust.PostFdt M0.Runtime.View M0.Runtime.Report

def Stable (a : PAddr) (n : Nat) :=
  ∀ p ∈ footprint, p.apart ⟨a.toNat,n⟩

instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by
  unfold Stable
  infer_instance

structure Published (b : BootConfig) (m : Memory) (t : Early.State) : Prop where
  sp : t.regs.get 2 = KernelInit.linked.second
  gp : bootGP t.regs
  fields : Allocation.Fields b t.mem (Allocation.table b)
  regions : Report.Regions b t.mem
  early : Word t.mem earlyPA 4 2
  level : Word t.mem Logger.logPA 1 0
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Word m a n v → Stable a n → Word t.mem a n v
  info : ∀ {a n v}, Word m a n v → (Interval.mk a.toNat n).inside
    ⟨Report.info.toNat,Copy.infoSize⟩ → Word t.mem a n v

private theorem extract {s : Span} {m t : Memory} (rel : Aligned.Rel m t)
    (mem : s ∈ m) (loc : View.available t (area s)) : hasSpan t s := by
  obtain ⟨_,_,_,f,hf,ht⟩ := rel
  obtain ⟨p,hp,inc⟩ := loc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  refine ⟨u,hu,inc,?_⟩
  intro j hj
  simp only [Interval.inside,area] at inc
  rw [hf s mem _ hj, ht u hu _ (by omega)]
  exact congrArg f (by omega)

private theorem payload {m : Memory} {d : Bytes} {b : BootConfig}
    (hsep : View.separated m) (space : Allocation.Space b m)
    (hf : Word m alloc 4 0) (has : hasSpan m ⟨alloc + 8,56,d⟩)
    (ok : Allocator.selected d (layoutFor b) = true) :
    Allocation.Fields b m (Allocation.table b) := by
  have readField {a : Addr} {v : Addr} (off : Nat)
      (hit : (Span.mk (alloc+8) 56 (fun _ => 0)).covers a 8 = true)
      (pos : (Span.mk (alloc+8) 56 (fun _ => 0)).offset a = off)
      (value : Early.read d off 8 = v) : Word m a 8 v := by
    rw [View.field hsep has hit]
    change Early.read d _ 8 = v
    exact (congrArg (fun j => Early.read d j 8) pos).trans value
  obtain ⟨h0,h8,h16,h24,h32,h40,h48⟩ := Allocator.fields d ok
  exact ⟨Allocation.hasInside space.low (by unfold Interval.inside; decide +kernel),
    Allocation.wholeWord hsep ⟨_,hf⟩,hf,
    readField 0 (by decide +kernel) (by decide +kernel) h0,
    readField 8 (by decide +kernel) (by decide +kernel) h8,
    readField 16 (by decide +kernel) (by decide +kernel) h16,
    readField 24 (by decide +kernel) (by decide +kernel) h24,
    readField 32 (by decide +kernel) (by decide +kernel) h32,
    readField 40 (by decide +kernel) (by decide +kernel) h40,
    readField 48 (by decide +kernel) (by decide +kernel) h48⟩

open private smaller part from M0.Runtime.Geometry.Source

private theorem returned {b : BootConfig} {m : Memory} {t : Early.State}
    {xs d vs : Bytes} {small : Memory}
    (source : Source b m) (gp : bootGP t.regs)
    (enc : encodes (slice vs 0x38) (layoutFor b).regions)
    (pre : hasSpan m ⟨Report.info,Copy.infoSize,vs⟩)
    (insp : Allocator.inspect (layoutFor b) ⟨t.regs,small⟩ = some (Allocator.tableMem vs))
    (rel : Aligned.Rel small t.mem) (fr : View.Frame (work xs d vs) m t.mem)
    (shape : t.mem.map area = m.map area) : Published b m t := by
  have space := source.space.transport shape
  have sep := space.sep
  match small with
  | ⟨a,n,ys⟩ :: ⟨f,k,lock⟩ :: ⟨q,j,data⟩ :: rest =>
    simp only [Allocator.inspect] at insp
    split at insp
    case isFalse => contradiction
    rename_i ok
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨sp,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,zero⟩,selected⟩ := ok
    obtain rfl := Option.some.inj insp
    have info' : hasSpan t.mem ⟨Report.info,Copy.infoSize,vs⟩ := by
      refine extract rel (by simp [Allocator.tableMem, Report.info]) (part space.after ?_)
      simp only [Interval.inside, area]
      decide +kernel
    have hasData : hasSpan t.mem ⟨alloc+8,56,data⟩ := by
      refine extract rel (by simp [alloc,Allocator.lockPA]) (part space.after ?_)
      simp only [Interval.inside,area]
      decide +kernel
    have flag : Word t.mem alloc 4 0 := by
      refine Aligned.word rel (by decide +kernel) ?_
      apply (Allocation.cons_word (by
        change (Span.mk stackPA 0xa0 (fun _ => 0)).covers alloc 4 ≠ true
        decide +kernel)).mpr
      apply (Allocation.head_word (by
        change (Span.mk alloc 4 (fun _ => 0)).covers alloc 4 = true
        decide +kernel)).mpr
      unfold Span.read Span.offset
      rw [show Allocator.lockPA = alloc by rfl,Nat.sub_self]
      exact Allocation.read_word _ _ _ _ (fun i hi => by rw [Nat.zero_add]; exact zero _ hi)
    refine ⟨sp,gp,payload sep space flag hasData selected,
      (Metadata.regions_iff sep (smaller info')).mpr enc,?_,?_,shape,?_,?_⟩
    · exact Aligned.word rel (by decide +kernel) (Metadata.containsWord rel.1
        (by simp [Allocator.tableMem,Metadata.slot,Publish.bytes]))
    · refine Aligned.word rel (by decide +kernel) ?_
      unfold Word
      kernel_rfl
    · intro a n v h stable
      apply fr _ h
      unfold View.outside
      rw [sameArea]
      exact stable
    · intro a n v h loc
      have hit : (Span.mk Report.info Copy.infoSize vs).covers a n = true := inside_iff.mp loc
      exact (View.field sep info' hit).mpr ((View.field source.space.sep pre hit).mp h)
  | [] | [_] | [_,_] => contradiction

theorem publish {b : BootConfig} {m : Memory} {r : RegMap} (h : Source b m)
    (valid : (layoutFor b).Valid) (prefer : Prefer (layoutFor b)) (top : b.ram.limit < 2^32)
    (sp : r.get 2 = KernelInit.linked.second) (gp : bootGP r) :
    ∃ t, program.run b.ram Allocator.callPC ⟨r,m⟩ 42 = some (Allocator.retPC,t) ∧
      Published b m t := by
  obtain ⟨xs,d,vs,small,enc,pre⟩ := h.small
  obtain ⟨t,foot,run,reg,observed,rel,frame,shape⟩ := dispatch valid prefer top r xs d vs sp gp small enc
  exact ⟨t,run,returned h reg enc pre observed rel frame shape⟩

/-- The caller supplies only the independent pre-existing Once and
CPU-local template values. The lock and seven descriptor words are
established by execution. -/
theorem Published.contents {b : BootConfig} {m : Memory} {t : Early.State}
    (out : Published b m t) (ptr : Word m storages 8 0) (len : Word m (storages+8) 8 0)
    (state : Word m Allocation.flag 4 0)
    (offset : Word m (Allocation.wordAt Allocation.sourcePA 131) 8 0xffffffff00000000)
    (mode : Word m (Allocation.wordAt Allocation.sourcePA 134) 8 8)
    (id : Word m Allocation.current 4 0) : Allocation.Contents b t.mem := by
  obtain ⟨_,_,hf,ha,hb,hl,hs,hh,hc,ht⟩ := out.fields
  exact ⟨hf,ha,hb,hl,hs,hh,hc,ht,out.keep ptr (by decide +kernel),
    out.keep len (by decide +kernel),out.keep state (by decide +kernel),
    out.keep offset (by decide +kernel),out.keep mode (by decide +kernel),
    out.keep id (by decide +kernel)⟩

end M0.Runtime.Geometry.Selection
