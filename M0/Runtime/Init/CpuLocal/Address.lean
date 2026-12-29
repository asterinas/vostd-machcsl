import M0.Code.Move
import M0.Runtime.Init.CpuLocal.Interrupt
import M0.Layout.AddressPair

/-! Interleaved address materializations for CPU-local data. Both
link-time targets move with the code. The live gp selects the instance.
No premise about gp is needed to derive the effective address. -/
namespace M0.CpuLocal
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Mapped.AddressPair

set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def sectionPair : Pair := ⟨rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [44])],
                           rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [46])]⟩
def slotPair : Pair := ⟨rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [45])],
                        rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [47])]⟩

def addressAt (pc : Addr) : Switch.Code :=
  rv_move% KA.initSnapshot (KA.ostdInit [43] => pc) [43, 50]

structure Placement (pc base slot : Addr) : Prop where
  code : CodeRange pc 24
  sectionBase : target sectionPair (pc+2) = base
  idSlot : target slotPair (pc+6) = slot

def address (gp base slot : Addr) := gp + (slot - base)

theorem primary (base slot : Addr) : address base base slot = slot := by
  rw [address, BitVec.add_comm, BitVec.sub_add_cancel]

def atStore (r : RegMap) (base slot : Addr) :=
  ((r.set 11 base).set 12 (slot-base)).set 10 (address (r.get 3) base slot)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem locate (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) {pc base slot : Addr} (loc : Placement pc base slot) :
    path (GF := GF) cpu c pc (gprFile cpu r) (addressAt pc) (pc+22)
      (gprFile cpu (atStore r base slot)) := by
  let a := r.set 10 (r.get 3)
  let b := a.set 11 (intermediate sectionPair (pc+2))
  let d := b.set 12 (intermediate slotPair (pc+6))
  let e := d.set 11 base
  let f := e.set 12 slot
  let g := f.set 12 (slot-base)
  have h0 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c pc (pc+2) 10 0 3 (by decide) r
  rw [show r.get 0 = 0#64 by rfl, BitVec.zero_add] at h0
  have h1 := execSpecF_auipc (GF := GF) cpu (DFrac.own 1) c (pc+2) (pc+6)
    (upper sectionPair) 11 (by decide) a
  have h2 := execSpecF_auipc (GF := GF) cpu (DFrac.own 1) c (pc+6) (pc+10)
    (upper slotPair) 12 (by decide) b
  have h3 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (pc+10) (pc+14)
    (lower sectionPair) 11 11 (by decide) d
  rw [show d.get 11 + BitVec.signExtend 64 (lower sectionPair) = base from loc.sectionBase] at h3
  have h4 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (pc+14) (pc+18)
    (lower slotPair) 12 12 (by decide) e
  rw [show e.get 12 + BitVec.signExtend 64 (lower slotPair) = slot from loc.idSlot] at h4
  have h5 := execSpecF_sub (GF := GF) cpu (DFrac.own 1) c (pc+18) (pc+20) 12 12 11 (by decide) f
  have h6 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c (pc+20) (pc+22) 10 10 12 (by decide) g
  have hg : g.set 10 (g.get 10 + g.get 12) = atStore r base slot := by
    rw [show g.get 10 = r.get 3 by rfl, show g.get 12 = slot-base by rfl]
    funext i
    by_cases hm : i = 10
    · subst i; rfl
    by_cases hn : i = 11
    · subst i; rfl
    by_cases hp : i = 12
    · subst i; rfl
    simp only [g,f,e,d,b,a,atStore,RegMap.set_other _ _ _ _ hm,
      RegMap.set_other _ _ _ _ hn,RegMap.set_other _ _ _ _ hp]
  rw [hg] at h6
  unfold addressAt
  refine stepAt (P' := gprFile cpu a) hc (h0.frameL _) ?_ (loc.code.start (by decide)) rfl
  refine stepAt (P' := gprFile cpu b) hc (h1.frameL _) ?_
    (loc.code.atOffset 2 rfl (by decide))
    (by change pc + 2 + 4 = pc + 6; rw [BitVec.add_assoc]; rfl)
  refine stepAt (P' := gprFile cpu d) hc (h2.frameL _) ?_
    (loc.code.atOffset 6 rfl (by decide))
    (by change pc + 6 + 4 = pc + 10; rw [BitVec.add_assoc]; rfl)
  refine stepAt (P' := gprFile cpu e) hc (h3.frameL _) ?_
    (loc.code.atOffset 10 rfl (by decide))
    (by change pc + 10 + 4 = pc + 14; rw [BitVec.add_assoc]; rfl)
  refine stepAt (P' := gprFile cpu f) hc (h4.frameL _) ?_
    (loc.code.atOffset 14 rfl (by decide))
    (by change pc + 14 + 4 = pc + 18; rw [BitVec.add_assoc]; rfl)
  refine stepAt (P' := gprFile cpu g) hc (h5.frameL _) ?_
    (loc.code.atOffset 18 rfl (by decide))
    (by change pc + 18 + 2 = pc + 20; rw [BitVec.add_assoc]; rfl)
  exact stepAt hc (h6.frameL _) (done cpu _ _ _)
    (loc.code.atOffset 20 rfl (by decide))
    (by change pc + 20 + 2 = pc + 22; rw [BitVec.add_assoc]; rfl)

end M0.CpuLocal
