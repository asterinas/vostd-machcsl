import M0.Runtime.Kspace.Pool.LocalInsert.Rear
import M0.Runtime.Kspace.Pool.LocalInsert.Issue

/-! Before the list splice, the insertion path reuses an existing
tag (possibly just assigned by the buddy probe) or takes the next
ID itself. Exactly the same ID is then carried into the new node. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert.Rear
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open FrameAllocator FrameAllocator.Insertion Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {b : BootConfig} {s t : State} {lo base head id source : PAddr} {k : Nat} {reuse : Bool}

structure Inputs (b : BootConfig) (s : State) (lo base : PAddr) (k : Nat)
    (head id source : PAddr) (reuse : Bool) : Prop where
  small : k < 18
  table : Table base 18
  cursor : s.regs.get 9 = Unused.cursor lo
  set : s.regs.get 27 = base
  order : Word s.mem (Slot.pa b lo 2) 8 (BitVec.ofNat 64 k)
  value : Word s.mem (field base k 0) 8 head
  ident : Word s.mem (field base k 24) 8 (if reuse then id else 0)
  count : Word s.mem ListId.counter 8 source
  nz : id ≠ 0
  fresh : reuse = false → id = source ∧ id.toNat < 2^63-1

structure Tagged (s t : State) (base : PAddr) (k : Nat) (head id source : PAddr) : Prop where
  keeps : Probe.Keeps s t
  list : t.regs.get 10 = bucketVA base k
  front : t.regs.get 11 = head
  tag : t.regs.get 12 = id
  label : Word t.mem (field base k 24) 8 id
  count : Word t.mem ListId.counter 8 source
  trace : ∃ m, Writes s.mem m ListId.counter 8 ∧ Writes m t.mem (field base k 24) 8

theorem checked (h : Inputs b s lo base k head id source reuse) :
    Early.run (entry+290) (Push.loaded s k) test imageBank =
      some (if reuse then entry+306 else entry+326,
        Push.checked s base 18 k (if reuse then id else 0) head) := by
  have exec := Push.run testLinked (by decide +kernel) (by decide +kernel) h.small
    h.table.capacityOK h.set ⟨h.table.legalAt k h.small 24,h.ident⟩
    ⟨h.table.legalAt k h.small 0,h.value⟩
  have nz := h.nz
  cases reuse <;> simp only [ite_true,Bool.false_eq_true,ite_false,ite_eq_right nz] at exec ⊢ <;>
    exact exec

theorem keep (s : State) (base : PAddr) (k : Nat) (id head : PAddr) :
    Probe.Keeps s (Push.checked s base 18 k id head) := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem assigned (h : Inputs b s lo base k head id id false)
    (inc : ListId.Post (Push.checked s base 18 k 0 head) t id) :
    Tagged s (Inspect.installed t base k id) base k head id (id+1) := by
  obtain ⟨same,tag,count⟩ := Inspect.post (base := base) (k := k)
    (t := Push.checked s base 18 k 0 head)
    ⟨_,h.ident⟩ (h.table.counterField h.small 24) (keep s base k 0 head) inc
  exact ⟨same,inc.keeps 10,inc.keeps 11,inc.old,tag,count,_,inc.writes,Writes.store _ _ _ _⟩

theorem dispatch [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va lo 2) (Slot.pa b lo 2))
    (h : Inputs b s lo base k head id source reuse) :
    ∃ t, Binary.path phys K cpu cfg (entry+288) (s.own cpu)
      (labelRows ++ if reuse then [] else newId) (Publish.tagPC (entry+306) reuse)
      (t.own cpu) ∧ Tagged s t base k head id (if reuse then source else source+1) := by
  have read := Enlist.load cpu hc access (s := s) dyn (entry+288) order 9 10 16 (BitVec.ofNat 64 k)
    (by rw [h.cursor]; rfl) h.order
  have start := read.append (Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checked h))
  cases reuse
  · obtain ⟨eq,safe⟩ := h.fresh rfl
    subst source
    obtain ⟨t,run,inc⟩ := Issue.path cpu hc bank access insertLinked
      (s := Push.checked s base 18 k 0 head) h.count safe
    have slot := inc.writes.has (show Has s.mem (field base k 24) 8 from ⟨_,h.ident⟩)
    have last := Publish.assign (s := t) installLinked (h.table.legalAt k h.small 24) slot
      (inc.keeps 10) inc.old
    have store := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ last
    exact ⟨_,start.append (run.append store),assigned h inc⟩
  exact ⟨_,start.append (Binary.done cpu _ _ _),
    keep s base k id head,rfl,rfl,rfl,h.ident,h.count,_,.refl _ _ _,.refl _ _ _⟩

end M0.Runtime.Kspace.Pool.LocalInsert.Rear
