import M0.DeviceTree.Reservations.ReservePath

/-! Run the four reservation-map setup blocks on the actual frame. The two
scratch areas are disjoint from the first region, its count, and the
saved FDT pointer. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Reserve
open Geometry M0.Regions M0.Regions.Normalize M0.Rust.PostFdt View Allocation
open private M0.Runtime.Geometry.Parser.frame from M0.Runtime.Geometry.Parser

variable {m t : Memory} {pa : PAddr} {dt : File} {img : Image} {b : BootConfig}
    {x y z : Bytes} {a : PAddr} {n : Nat}

def footprint := (work (fun _ => 0) (fun _ => 0) (fun _ => 0)).map area

def outside (a : PAddr) (n : Nat) := ∀ q ∈ footprint, q.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (outside a n) := by unfold outside; infer_instance

theorem preserve (ctx : Parser.Context b m) (pub : Discover.Published img pa dt m)
    (hi : globalPA.toNat+56 ≤ pa.toNat) (shape : t.map area = m.map area)
    (free : View.Frame (work x y z) m t) (global : hasSpan t (desc (Find.raw pa dt))) :
    Parser.Context b t ∧ Discover.Published img pa dt t := by
  have keep {a n v} (w : Report.Word m a n v) (h : outside a n) : Report.Word t a n v :=
    free h w
  have links : Return.Links t := ⟨keep ctx.frame.links.ra (by decide +kernel),
    keep ctx.frame.links.info (by decide +kernel),keep ctx.frame.links.flag (by decide +kernel),
    keep ctx.frame.links.tail (by decide +kernel)⟩
  have f := M0.Runtime.Geometry.Parser.frame (stable := outside) ctx.frame shape keep
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) links
  have sep : View.separated t := by unfold View.separated; rw [shape]; exact ctx.sep
  refine ⟨⟨f,sep,keep ctx.addr (by decide +kernel),?_,keep ctx.offset (by decide +kernel)⟩,
    Discover.asSpan (keep (Discover.asWord ctx.sep pub.file) ?_),
    Discover.asSpan (keep (Discover.asWord ctx.sep pub.ro) ?_),global,keep pub.flag (by decide +kernel)⟩
  · have hit : (desc (Find.raw pa dt)).covers CollectEnd.header 4 = true := by
      change (desc (fun _ => 0)).covers CollectEnd.header 4 = true
      decide +kernel
    rw [View.field sep global hit]
    exact (View.field ctx.sep pub.desc hit).mp ctx.len
  · have bound : ∀ q ∈ footprint, q.start+q.len ≤ globalPA.toNat+56 := by decide +kernel
    exact fun q hq => Or.inl (Nat.le_trans (bound q hq) hi)
  change outside initRoPA initRoSize
  decide +kernel

structure Ready (img : Image) (pa : PAddr) (dt : File) (b : BootConfig) (t : State) : Prop where
  context : Parser.Context b t.mem
  published : Discover.Published img pa dt t.mem
  regs : Reserved.known t.regs initial = true
  gp : bootGP t.regs
  row : ∃ ds, hasSpan t.mem (Geometry.Normalize.input ds) ∧ (ramFor b).atOffset ds 0
  count : Report.Word t.mem Search.gapPA 8 1
  ptr : Report.Word t.mem iter 8 (Rust.linearVA pa + off dt)
  size : Report.Word t.mem (iter+8) 8 (left dt)

theorem prepareFrame [platform : Board] {fw : Nat} (i : Input machine dt pa fw) {s : State}
    (p : Plan i.config allowHigh) (ok : i.tailOK img = true)
    (h : i.AtReservations img n s) (bound : (off dt).toNat < dt.size) :
    ∃ t, program.run i.config.ram KA.reservations s 4 = some (pc,t) ∧
      Ready img pa dt i.config t ∧
      (∀ {a k x}, Report.Word s.mem a k x → outside a k → Report.Word t.mem a k x) := by
  obtain ⟨x,hx⟩ := View.take (base := iter) (n := 24)
    (Buffers.inside h.context.frame.lo (by unfold Interval.inside; decide +kernel))
  obtain ⟨y,hy⟩ := View.take (base := out) (n := 24)
    (Buffers.inside h.context.frame.lo (by unfold Interval.inside; decide +kernel))
  let z := Find.raw pa dt
  let d := first y (Rust.linearVA pa + off dt) (left dt)
  obtain ⟨u,exec,args,gp,shape⟩ := beginMap i s.regs x y h.regs bound
  have eq : (work x y z).map area = footprint := rfl
  have ss : View.separated (work x y z) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (work x y z) := by unfold View.backed; rw [eq]; decide +kernel
  have lifted := View.sites_bank (Return.backing p.image bk) exec
  have sub : Submem (work x y z) s.mem := by
    intro v hv
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact hx
    · exact hy
    exact h.published.desc
  have rel : simulation.holds ⟨s.regs,work x y z⟩ s := ⟨rfl,relate ss h.context.sep sub⟩
  obtain ⟨t,run,q,free,_⟩ := View.run rel (Replay.Program.of_sites flat lifted)
  change View.Frame (work x y z) s.mem t.mem at free
  have gd : hasSpan t.mem (desc z) := Discover.liftSpan q.2
    ⟨_,by rw [shape]; exact List.mem_of_getElem? (i := 2) rfl,Subspan.refl _⟩
  have it : hasSpan t.mem (copy x d) := Discover.liftSpan q.2
    ⟨_,by rw [shape]; exact List.mem_cons_self,Subspan.refl _⟩
  obtain ⟨ctx,pub⟩ := preserve h.context h.published (Discover.above ok) (runShape run) free gd
  obtain ⟨ds,hd,row⟩ := h.row
  refine ⟨t,run,⟨ctx,pub,by rw [← q.1]; exact args,by rw [← q.1,← gp]; exact h.gp,
    ⟨ds,Discover.asSpan (free ?_ (Discover.asWord h.context.sep hd)),row⟩,
    free (show outside Search.gapPA 8 by decide +kernel) h.count,?_,?_⟩,fun w k => free k w⟩
  · change outside (phys destination) 0x3000
    decide +kernel
  · rw [View.field ctx.sep it (show (Span.mk iter 24 (fun _ => 0)).covers iter 8 = true by decide +kernel)]
    simp only [Span.read,Span.offset,copy,Span.set,Nat.sub_self]
    exact (copied x y (Rust.linearVA pa + off dt) (left dt)).1
  rw [View.field ctx.sep it (show (Span.mk iter 24 (fun _ => 0)).covers (iter+8) 8 = true by decide +kernel)]
  have shift : (copy x d).offset (iter+8) = 8 := by
    change (iter+8).toNat - iter.toNat = 8
    decide +kernel
  rw [Span.read,shift]
  exact (copied x y (Rust.linearVA pa + off dt) (left dt)).2

theorem prepare [platform : Board] {fw : Nat} (i : Input machine dt pa fw) {s : State}
    (p : Plan i.config allowHigh) (ok : i.tailOK img = true)
    (h : i.AtReservations img n s) (bound : (off dt).toNat < dt.size) :
    ∃ t, program.run i.config.ram KA.reservations s 4 = some (pc,t) ∧
      Ready img pa dt i.config t := by
  obtain ⟨t,run,post,_⟩ := prepareFrame i p ok h bound
  exact ⟨t,run,post⟩

end Reserve

end M0.Runtime.Reloc
