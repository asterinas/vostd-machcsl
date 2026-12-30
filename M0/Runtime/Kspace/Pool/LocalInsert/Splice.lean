import M0.Runtime.Kspace.Pool.LocalInsert.Dispatch
import M0.Runtime.FrameAllocator.Insertion.Result
import M0.Runtime.FrameAllocator.PushFront.More.Head

/-! The empty and nonempty cases join after updating the old head's
back pointer or writing the tail field of an empty bucket. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert.Rear
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open FrameAllocator FrameAllocator.Insertion Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Ready (b : BootConfig) (s : State) (base lo : PAddr) (k : Nat)
    (id total : PAddr) (xs : List PAddr) : Prop extends Splice.Ready b s.mem base lo 18 k id total xs where
  cursor : s.regs.get 9 = Unused.cursor lo
  list : s.regs.get 10 = bucketVA base k
  front : s.regs.get 11 = Lists.front xs
  tag : s.regs.get 12 = id
  size : s.regs.get 19 = Buddy.size k
  pool : s.regs.get 27 = base

def marked (b : BootConfig) (base lo : PAddr) (k : Nat) (id : PAddr) (s : State) : State :=
  ⟨s.regs.set 12 (bucketVA base k),withTag b lo id s.mem⟩

def published (b : BootConfig) (base lo : PAddr) (k : Nat) (id : PAddr) (xs : List PAddr)
    (s : State) : State :=
  ⟨(Publish.newHead lo base k (marked b base lo k id s)).regs,
    Splice.publish b base lo k id xs s.mem⟩

def installed (b : BootConfig) (base lo : PAddr) (k : Nat) (id : PAddr) (xs : List PAddr)
    (s : State) : State :=
  ⟨(published b base lo k id xs s).regs,Splice.linked b base lo k id xs s.mem⟩

def counted (b : BootConfig) (base lo : PAddr) (k : Nat) (id total : PAddr) (xs : List PAddr)
    (s : State) : State :=
  Count.counted base 18 k (BitVec.ofNat 64 xs.length) total (installed b base lo k id xs s)

def body (xs : List PAddr) := if xs.isEmpty then entry+312 else entry+356

variable {b : BootConfig} {s : State} {lo base id total a : PAddr} {k : Nat} {xs : List PAddr}

theorem Ready.slot (h : Ready b s base lo k id total xs) :
    Has (marked b base lo k id s).mem (field base k 0) 8 :=
  (show Has s.mem (field base k 0) 8 from ⟨_,h.bucket.head⟩).put _ _ _

theorem Ready.emptyRun (p : Plan b) (h : Ready b s base lo k id total []) :
    Early.run (entry+312) (marked b base lo k id s) (empty ++ replace ++ tail) imageBank =
      some (entry+368,published b base lo k id [] s) :=
  Publish.empty (s := marked b base lo k id s) emptyLinked (by decide +kernel) (by decide +kernel)
    h.list h.cursor h.front rfl ⟨h.table.legalAt k h.small 8,
      other h.bucket.tail (.inr (h.after p h.frame 8 7)) id⟩
    (h.table.legalAt k h.small 0) h.slot

theorem Ready.countRun (p : Plan b) (h : Ready b s base lo k id total xs) :
    Early.run (entry+372) (installed b base lo k id xs s) count imageBank =
      some (entry+388,counted b base lo k id total xs s) :=
  Count.run (t := installed b base lo k id xs s) countLinked h.table.capacityOK
    h.list h.pool h.size ⟨h.table.legalAt k h.small 16,h.length p⟩ ⟨h.table.total,h.totalWord p⟩

theorem Ready.nonzero (p : Plan b) (cov : Descriptor.covered b)
    (h : Ready b s base lo k id total (a::xs)) : s.regs.get 11 ≠ 0 := by
  rw [h.front]
  exact PushFront.More.cursor_ne p cov h.bucket.chain.1.frame

theorem Ready.cond (p : Plan b) (cov : Descriptor.covered b)
    (h : Ready b s base lo k id total xs) : bcond .BNE (s.regs.get 11) 0 = !xs.isEmpty := by
  cases xs with
  | nil => rw [h.front]; rfl
  | cons a ys => exact bne_iff_ne.mpr (h.nonzero p cov)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {y}, Slot.Frame b y → ∀ i, i < 8 →
      Claim.Dynamic cpu cfg K (Slot.va y i) (Slot.pa b y i))

include hc bank p cov access dyn

theorem tagPath (reuse : Bool) (h : Ready b s base lo k id total xs) :
    Binary.path phys K cpu cfg (Publish.tagPC (entry+306) reuse) (s.own cpu)
      (tagRows reuse) (body xs) ((marked b base lo k id s).own cpu) := by
  have write := Insertion.tagAt cpu hc access (u := s) (tag := tag reuse)
    (p := Publish.tagPC (entry+306) reuse) (tailPC := Publish.goPC (entry+306) reuse)
    (dyn h.frame 7 (by decide)) h.cursor h.tag ⟨_,h.owned.tag⟩
    (by cases reuse <;> rfl) (by cases reuse <;> decide +kernel)
    (by cases reuse <;> decide +kernel)
  have branch := Publish.go (take := !xs.isEmpty) (s := ⟨s.regs,withTag b lo id s.mem⟩) (goLinked reuse)
    (by decide +kernel) (by decide +kernel) h.list (by exact Ready.cond (s := s) p cov h)
  have eq : (if !xs.isEmpty then entry+306+50 else entry+306+6) = body xs := by
    cases xs <;> rfl
  rw [eq] at branch
  exact write.append (Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ branch)

theorem morePath (h : Ready b s base lo k id total (a::xs)) :
    Binary.path phys K cpu cfg (entry+356) ((marked b base lo k id s).own cpu)
      moreRows (entry+368) ((published b base lo k id (a::xs) s).own cpu) := by
  let u := marked b base lo k id s
  let v := Publish.newHead lo base k u
  let w : State := ⟨v.regs,put (Slot.pa b a 1) 8 (Unused.cursor lo) v.mem⟩
  have frame := h.bucket.chain.1.frame
  have diff : lo ≠ a := fun eq => h.absent (List.mem_cons.mpr (.inl eq))
  have old : Word u.mem (Slot.pa b a 1) 8 0 :=
    other h.bucket.chain.1.second (Splice.slotApart p h.frame frame diff 7 1) id
  have read := Enlist.load cpu hc access (s := u) (dyn frame 1 (by decide))
    (entry+356) prior 11 12 8 0 (congrArg (·+8) h.front) old
  have update := Publish.more (s := u) moreLinked (by decide +kernel) (by decide +kernel)
    h.list h.cursor (by exact Ready.nonzero (s := s) p cov h) (h.table.legalAt k h.small 0) h.slot
  have change := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ update
  have write := Fill.store cpu hc access (s := v) (dyn frame 1 (by decide))
    (entry+322) prev 11 9 8 (Unused.cursor lo) (congrArg (·+8) h.front) h.cursor
    ((show Has u.mem (Slot.pa b a 1) 8 from ⟨_,old⟩).put _ _ _)
  have resume := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (Publish.jump (p := entry+306) jumpLinked (by decide +kernel) w)
  exact ((read.append change).append write).append resume

theorem splicePath (reuse : Bool) (h : Ready b s base lo k id total xs) :
    Binary.path phys K cpu cfg (Publish.tagPC (entry+306) reuse) (s.own cpu)
      ((tagRows reuse ++ spliceRows xs) ++ links ++ code count)
      (entry+388) ((counted b base lo k id total xs s).own cpu) := by
  have install := tagPath cpu hc bank p cov access dyn reuse h
  have trace : Binary.path phys K cpu cfg (body xs) ((marked b base lo k id s).own cpu)
      (spliceRows xs) (entry+368) ((published b base lo k id xs s).own cpu) := by
    cases xs with
    | nil => exact Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (h.emptyRun p)
    | cons _ _ => exact morePath cpu hc bank p cov access dyn h
  have room := Splice.published b base lo k id xs s.mem
  have link := Insertion.linkAt cpu hc access (p := entry+368) (first := first) (second := second)
    (u := published b base lo k id xs s) (dyn h.frame) h.cursor h.front rfl
    (room.has ⟨_,h.owned.first⟩) (room.has ⟨_,h.owned.second⟩)
    rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl
  have total := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (h.countRun p)
  exact ((install.append trace).append link).append total

end M0.Runtime.Kspace.Pool.LocalInsert.Rear
