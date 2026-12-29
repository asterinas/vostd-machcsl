import M0.Runtime.Allocation.Spill.Exhaustion
import M0.Safety.Spill

/-! A fully instantiated AP caller. A reserved row cuts off the low
arena after the table and one page. The next two copies exactly fill
the selected high range. The machine execution has no input hypotheses. -/
namespace Tests.M0.APFallback
open MachCSL LeanRV64D _root_.M0 M0.Runtime M0.Runtime.Allocation M0.Early
open M0.Runtime.Report M0.Regions.Normalize

set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

private def board := { bootConfig with
  harts := 4, ram := ⟨0x80000000,0x100000000⟩, dtbReserve := 0x200000 }

private def regions : List Region :=
  [⟨0x80290000,0x2000,8⟩, ⟨0x80292000,0x1000,4⟩, ⟨0x100001000,0x2000,8⟩]

private theorem selected : Geometry.Selection.Backed regions board.ram := by
  constructor
  · constructor
    · simp only [regions,List.forall_mem_cons]
      unfold FrameMeta.Extrema.validEntry
      decide +kernel
    · simp only [regions,List.pairwise_cons,List.forall_mem_cons]
      decide +kernel
  · simp only [regions,List.forall_mem_cons]
    decide +kernel
  exact ⟨_,List.mem_cons_self,rfl,by decide⟩

private def layout := Spill.selected board selected

private theorem valid : layout.Valid := by
  have p : Plan board :=
    ⟨by constructor <;> decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact Spill.selectedValid p selected (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Initialize only the live words and two source constants. -/
private def contents (pool : Pools.Arena) (i : Nat) : BitVec 8 :=
  let p := 0x80200000 + 8*(i/8)
  let v : PAddr :=
    if p = (alloc+8).toNat then 1
    else if p = (alloc+0x10).toNat ∨ p = bump.toNat then pool.lowBase
    else if p = (alloc+0x18).toNat then pool.lowLimit
    else if p = (alloc+0x20).toNat ∨ p = (alloc+0x38).toNat then pool.highBase
    else if p = (alloc+0x28).toNat then pool.highLimit
    else if p = (wordAt sourcePA apHartWord).toNat then 0xffffffff00000000
    else if p = (wordAt sourcePA flushWord).toNat then 8
    else 0
  nthByte (n := 8) v (i%8)

private def low : Span := ⟨0x80200000,0x92000,contents layout.arena⟩
private def high : Span := ⟨0x100001000,0x2000,fun _ => 0xa5⟩
private def mem : Memory := [low,high]

private theorem available {a : PAddr} {n : Nat} (ok : low.covers a n = true) :
    Has mem a n := ⟨_,(head_word ok).mpr rfl⟩

private theorem before : Spill.Before layout mem := by
  have sep : View.separated mem := by unfold View.separated; decide +kernel
  have src : Readable mem sourcePA := by
    intro i hi
    have pos := src_eq (Nat.le_of_lt hi)
    have fit : 0x80200000 ≤ sourcePA.toNat ∧ sourcePA.toNat + 4096 ≤ 0x80292000 := by
      decide +kernel
    apply available
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]
    change 0x80200000 ≤ _ ∧ _ + 8 ≤ 0x80200000 + 0x92000
    omega
  have backed := Spill.backed valid sep src
    ⟨View.area low,List.mem_cons_self,by unfold View.Interval.inside; decide +kernel⟩
    ⟨View.area high,by simp [mem],by unfold View.Interval.inside; decide +kernel⟩
  have stack : Stack mem := by
    intro i hi
    have fit : 0x80200000 ≤ framePA.toNat ∧ framePA.toNat + 80 ≤ 0x80292000 := by decide +kernel
    have pos := wordAt_eq (a := framePA) (i := i) (by omega)
    apply available
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]
    change 0x80200000 ≤ _ ∧ _ + 8 ≤ 0x80200000 + 0x92000
    omega
  refine ⟨stack,⟨available (by decide +kernel),wholeWord sep (available (by decide +kernel)),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,wholeWord sep (available (by decide +kernel))⟩,
    available (by decide +kernel),available (by decide +kernel),⟨?_,?_,0,?_,rfl⟩,backed⟩
  all_goals
    apply (head_word (s := low) (by decide +kernel)).mpr
    decide +kernel

private def input : State :=
  let r : RegMap := fun _ => 0
  ⟨((r.set 2 KernelInit.linked.second).set 3 KA.cpuLocal).set 8 4,mem⟩

example : ∃ (k : Nat) (t : State), program.run board.ram invoke input k = some (KA.frameMeta,t) ∧
    Word t.mem storages 8 (direct 0x80290000) ∧ Word t.mem flag 4 2 ∧
    Word t.mem 0x80290000 8 0x80291000 ∧ Word t.mem 0x80290008 8 0x100001000 ∧
    Word t.mem 0x80290010 8 0x100002000 ∧
    Word t.mem bump 8 0x80292000 ∧ Word t.mem (alloc+0x38) 8 0x100003000 ∧
    Word t.mem (wordAt 0x100002000 flushWord) 8 8 := by
  obtain ⟨k,t,_,_,run,post⟩ := Spill.fromCaller (s := input) valid rfl rfl rfl before
  obtain ⟨_,_,done⟩ := post.copies
  exact ⟨k,t,run,post.base,post.flag,(done 0 (by decide)).cell,(done 1 (by decide)).cell,
    (done 2 (by decide)).cell,post.fields.cursor,post.fields.last,(done 2 (by decide)).data.2.1⟩

-- The same memory only suffices for the first three of four APs.
-- Refuse the last allocation before publishing the Once descriptor.
private def five := { board with harts := 5 }
private def partialLayout : Spill.Layout five := ⟨layout.arena,layout.upper⟩

private theorem partialValid : partialLayout.Valid partialLayout.availablePages := by
  have p : Plan five :=
    ⟨by constructor <;> decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact ⟨p.spillPlan,rfl,valid.base,valid.fits,by decide +kernel,valid.split,valid.start,valid.aligned,
    valid.capacity,valid.accessible,valid.mapped,by decide +kernel⟩

example : ∃ (k : Nat) (t out : State),
    let r := ((input.regs.set 8 5).set 10 5).set 1 resume
    program.run five.ram KA.copyBsp ⟨r,mem⟩ k = some (Spill.Demand.page.failure,t) ∧
    Early.run Spill.Demand.page.failure t Spill.Demand.page.sites five.ram =
      some (KA.unwrapFailed,out) ∧
    out.regs.get 10 = Spill.Demand.page.location ∧ Word out.mem flag 4 0 ∧
    Word out.mem (alloc+0x38) 8 0x100003000 ∧ Word out.mem 0x80290010 8 0x100002000 := by
  have h : Spill.Before partialLayout mem partialLayout.availablePages :=
    ⟨before.stack,before.fields,before.empty,before.id,before.count,before.template,
      before.backed.src,before.backed.table,before.backed.dest,before.backed.sep⟩
  let r := ((input.regs.set 8 5).set 10 5).set 1 resume
  have args : Args five r := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨k,t,out,run,jump,post⟩ := Spill.outOfPages partialValid (by decide +kernel) args h
  obtain ⟨_,_,_,done⟩ := post.pages
  exact ⟨k,t,out,run,jump,post.location,post.empty.zero,post.fields.last,(done 2 (by decide)).cell⟩

-- A three-page pointer table cannot be split over two two-page pools.
-- Its distinct call site passes a different source location to unwrap_failed.
private def many := { board with harts := 1026 }
private def large : State := ⟨(input.regs.set 2 callerSP).set 18 12288,mem⟩

example : ∃ (k : Nat) (t out : State),
    program.run many.ram (rv_pc% KA.copyBsp [28]) large k = some (Spill.Demand.table.failure,t) ∧
    Early.run Spill.Demand.table.failure t Spill.Demand.table.sites many.ram =
      some (KA.unwrapFailed,out) ∧
    out.regs.get 10 = Spill.Demand.table.location ∧ Word out.mem bump 8 0x80290000 ∧
    Word out.mem (alloc+0x38) 8 0x100001000 := by
  have ready : Spill.Demand.table.ready many large.regs := ⟨rfl,rfl⟩
  have short : Spill.Exhausted layout.arena (table board) layout.upper 12288 :=
    ⟨by decide +kernel,by constructor <;> decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel⟩
  obtain ⟨k,t,out,run,jump,post⟩ := Spill.rejected (s := large) (b := many) (d := .table)
    rfl valid.plan.image ready before.fields short
  exact ⟨k,t,out,run,jump,post.location,post.fields.cursor,post.fields.last⟩

-- A single usable region straddles the split. The table occupies 1024
-- pages, then 522608 AP pages fit below 4 GiB and 1680 in the high pool.
-- Instantiate the machine theorem without unrolling its iterations.
private def crossing := { board with harts := 524289 }
private def span : Span := ⟨0x80200000,0x80490000,contents (.ofBoot crossing)⟩

private theorem arena : Space crossing [span] := by
  constructor
  · simp [View.separated]
  case gaps =>
    have fits : ∀ i, (View.area (Input.Tail.bssGap i)).inside (View.area span) := by
      unfold View.Interval.inside
      decide +kernel
    exact fun i => ⟨_, List.mem_cons_self, fits i⟩
  all_goals
    exact ⟨View.area span,List.mem_cons_self,by unfold View.Interval.inside; decide +kernel⟩

private theorem values : Contents crossing [span] := by
  constructor
  all_goals
    apply (head_word (s := span) (by decide +kernel)).mpr
    decide +kernel

private def start : State := ⟨input.regs.set 8 524289,[span]⟩

example : Geometry.Crossing crossing ∧ ¬room crossing ∧
    ∃ (k : Nat) (t : State), program.run crossing.ram invoke start k = some (KA.frameMeta,t) ∧
      Word t.mem 0x8068cb78 8 0xfffff000 ∧ Word t.mem 0x8068cb80 8 0x100000000 ∧
      Word t.mem 0x8068fff8 8 0x10068f000 ∧ Word t.mem bump 8 0x100000000 ∧
      Word t.mem (alloc+0x38) 8 0x100690000 ∧ Word t.mem flag 4 2 := by
  have p : Plan crossing true :=
    ⟨by constructor <;> decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have geo : Geometry.Crossing crossing := by decide +kernel
  obtain ⟨v,h⟩ := Spill.adjacent arena values p geo.2.1 (by decide +kernel) geo.2.2
  obtain ⟨k,t,_,_,run,post⟩ := Spill.fromCaller (s := start) v rfl rfl rfl h
  obtain ⟨_,_,done⟩ := post.copies
  exact ⟨geo,geo.notRoom,k,t,run,(done 522607 (by decide)).cell,(done 522608 (by decide)).cell,
    (done 524287 (by decide)).cell,post.fields.cursor,post.fields.last,post.flag⟩

end Tests.M0.APFallback
