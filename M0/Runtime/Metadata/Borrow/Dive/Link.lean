import M0.Runtime.Metadata.Borrow.Dive.Proof

/-! Enter the high-mapping child from the root traversal. The LD
borrows its data from the existing translation resources. The branch
shares three instruction windows with every preceding iteration. -/
namespace M0.Runtime.Metadata.Borrow.Dive
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Walk (loadPC)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1700000
set_option maxRecDepth 65536

variable {s t u : State}

private theorem child {z : State} (pos : s.regs.get 19 = slotVA)
    (level : s.regs.get 9 = 3) (mask : s.regs.get 22 = 0x00fffffffffff000)
    (stack : s.regs.get 2 = z.regs.get 2) (mem : s.mem = z.mem)
    (eq : s = Skip.atHigh z) : Post z (enter (tested s pointer)) := by
  refine ⟨by rw [eq],?_,level,rfl,pos,stack,mem⟩
  change (pointer <<< 2) &&& s.regs.get 22 = KA.bootL3
  rw [mask]
  decide +kernel

theorem postOf (root : Root.Post u s) (walk : Walk.Post s t) :
    Post t (enter (tested (Skip.atHigh t) pointer)) := by
  obtain ⟨pos,_,mem⟩ := Skip.high root walk
  refine child pos ?_ ?_ (Skip.keepHigh t) mem rfl
  · rw [Skip.keepHigh,walk.nextLevel,Walk.child,root.level]
    decide +kernel
  rw [Skip.keepHigh,walk.regs]
  rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) :
    (contract (GF := GF) cpu s).Valid phys (T cpu) cpu cfg :=
  Early.run_pathIn covered cpu cfg hc _ _ _ _ _ (run s)

theorem load (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (pos : s.regs.get 19 = slotVA)
    (mask : s.regs.get 21 = 1) :
    path (GF := GF) cpu cfg loadPC (s.own cpu) Skip.rows startPC
      ((tested s pointer).own cpu) := by
  let head := (Skip.sites.head (by decide +kernel)).row
  have first := readPointer cpu hc loadPC (loadPC+4) 10 19 (by decide) s.regs pos (owns s.mem)
  have branch := Early.run_pathIn covered cpu cfg hc _ _ _ _ _
    (afterLoad (pte := pointer) mask (by decide +kernel))
  exact step (i := head) (pc' := loadPC+4) hc first
    (branch.skipSuffix (Early.code (Skip.sites.drop 3)))

theorem fromWalk (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (root : Root.Post u s) (walk : Walk.Post s t) :
    path (GF := GF) cpu cfg loadPC ((Skip.atHigh t).own cpu) (Skip.rows ++ rows) Root.dfsPC
      iprop(∃ y : State, ⌜Post t y⌝ ∗ y.own cpu) := by
  have mask : (Skip.atHigh t).regs.get 21 = 1 :=
    (Skip.keepHigh t (k := 21)).trans (Skip.identity root walk).1.mask
  have first := load cpu hc covered (Skip.high root walk).1 mask
  have last : path (GF := GF) cpu cfg startPC ((tested (Skip.atHigh t) pointer).own cpu)
      rows Root.dfsPC ((enter (tested (Skip.atHigh t) pointer)).own cpu) := valid cpu hc covered
  apply Binary.path.consequence (first.append last)
  · iintro H; iexact H
  iintro H
  iexists enter (tested (Skip.atHigh t) pointer)
  iframe H
  ipureintro
  exact postOf root walk

end M0.Runtime.Metadata.Borrow.Dive
