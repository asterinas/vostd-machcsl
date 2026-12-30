import M0.Runtime.Kspace.Pool.Detach.Head
import M0.Runtime.Kspace.Pool.Detach.Effects

/-! The descriptor and the list header have different virtual mappings.
For a singleton, the SD at backPC updates the tail in the ELF's data
segment. Otherwise it updates a word in another mapped descriptor. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Insertion (field)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s : State} {req k cap : Nat} {a id base : PAddr} {xs : List PAddr}

variable (src : Target)

private theorem tailStoreRun (h : Ready b s req k a [] id base cap) :
    Early.run src.backPC (shifted base s k a []) src.tailStore imageBank =
      some (src.firstPC,fixed base b s k a []) := by
  have room : Has (point base k [] s.mem) (field base k 8) 8 :=
    (show Has s.mem (field base k 8) 8 from ⟨_,h.bucket.tail⟩).put _ _ _
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% (Target.tailStore .shared)) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% (Target.tailStore .hart)) (by kernel_rfl)
  all_goals
    unfold shifted
    erw [Segment.store (op := .sd) (h.table.legalAt k h.small 8) room 0]
    rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {x}, Slot.Frame b x → ∀ j, j < 8 →
      Claim.Dynamic cpu cfg K (Slot.va x j) (Slot.pa b x j))

include hc access dyn

include bank in
theorem headPath (p : Plan b) (cov : Descriptor.covered b) (h : Ready b s req k a xs id base cap) :
    Binary.path phys K cpu cfg src.entry (s.own cpu) src.headRows (src.backEntry xs)
      ((pointed base s k a xs).own cpu) := by
  have first := h.bucket.chain.1
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (loadRun src h (PushFront.More.cursor_ne p cov first.frame))
  have prev := Enlist.load cpu hc access (s := loaded base s k a) (dyn first.frame 1 (by decide))
    src.prevPC src.prevRow 12 14 8 0 rfl first.second
    (by cases src <;> rfl) (by decide) (by cases src <;> decide +kernel)
  have succ := Enlist.load cpu hc access (s := (loaded base s k a).set 14 0)
    (dyn first.frame 0 (by decide)) src.nextPC src.nextRow 12 15 0 (Lists.front xs) rfl first.first
    (by cases src <;> rfl) (by decide) (by cases src <;> decide +kernel)
  have edit := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (replaceRun src p cov h)
  cases src <;> exact (start.append (prev.append succ)).append edit

include bank in
theorem backPath (h : Ready b s req k a xs id base cap) :
    Binary.path phys K cpu cfg (src.backEntry xs) ((pointed base s k a xs).own cpu) src.backRows src.firstPC
      ((fixed base b s k a xs).own cpu) := by
  cases xs with
  | nil =>
    have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (tailRun src base s k a)
    have store := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (tailStoreRun src h)
    have sub : code src.shift ⊆ code (src.more ++ src.shift) := by
      simp only [code,List.map_append]
      exact fun _ hi => List.mem_append_right _ hi
    have shiftedPath : Binary.path phys K cpu cfg src.shiftPC ((pointed base s k a []).own cpu)
        (code (src.more ++ src.shift)) src.backPC ((shifted base s k a []).own cpu) :=
      Replay.Program.embedTransition setup sub
    cases src <;> exact shiftedPath.append store
  | cons y ys =>
    have move := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (moveRun src base s k a y ys)
    have edit := Fill.store cpu hc access (s := shifted base s k a (y::ys))
      (dyn h.bucket.chain.2.1.frame 1 (by decide)) src.backPC src.backRow 16 14 8 0 rfl rfl
      ((backHas h).put (field base k 0) 8 (Unused.cursor y))
      (by cases src <;> rfl) (by cases src <;> decide +kernel)
    cases src <;> exact move.append edit

theorem clearPath (h : Ready b s req k a xs id base cap) :
    Binary.path phys K cpu cfg src.firstPC ((fixed base b s k a xs).own cpu) src.linkRows src.countPC
      ((cleared base b s k a xs).own cpu) := by
  have node := h.bucket.chain.1
  have addr : (fixed base b s k a xs).regs.get 12 = Unused.cursor a := by cases xs <;> rfl
  have room := repairShape base b k xs s.mem
  have first := Fill.store cpu hc access (s := fixed base b s k a xs) (dyn node.frame 0 (by decide))
    src.firstPC src.firstRow 12 0 0 0 (by rw [addr]; rfl) rfl (room.has ⟨_,node.first⟩)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  let t : State := ⟨(fixed base b s k a xs).regs,put (Slot.pa b a 0) 8 0 (repair base b k xs s.mem)⟩
  have second := Fill.store cpu hc access (s := t) (dyn node.frame 1 (by decide))
    src.secondPC src.secondRow 12 0 8 0 (congrArg (· + 8) addr) rfl ((room.has ⟨_,node.second⟩).put _ _ _)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  cases src <;> exact first.append second

end M0.Runtime.Kspace.Pool.Detach
