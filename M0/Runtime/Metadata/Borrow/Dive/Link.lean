import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Dive.Proof
import M0.Runtime.Metadata.Borrow.Walk.Child

/-! The two pointer PTEs call the same walker. Their loads borrow
different words from the high translation path. The BNE fallthrough
shares three instruction windows with every preceding iteration. -/
namespace M0.Runtime.Metadata.Borrow.Dive
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Walk (loadPC)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1700000
set_option maxRecDepth 65536

abbrev Second (z t : State) := Descent .child KA.bootL2 2 (Walk.atPointer z) z t

variable {s t u : State}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) :
    (contract (GF := GF) cpu s).Valid phys (T cpu) cpu cfg :=
  Early.run_pathIn covered cpu cfg hc _ _ _ _ _ (run s)

theorem load (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (k : Cell) (pos : s.regs.get 19 = k.va)
    (mask : s.regs.get 21 = 1) (ptr : k.word &&& 15 = 1) :
    path (GF := GF) cpu cfg loadPC (s.own cpu) Skip.rows startPC
      ((tested s k.word).own cpu) := by
  let head := (Skip.sites.head (by decide +kernel)).row
  have first := readPointer cpu hc k loadPC (rv_next% loadPC [1]) 10 19 (by decide) s.regs pos (owns s.mem)
  have branch := Early.run_pathIn covered cpu cfg hc _ _ _ _ _ (afterLoad mask ptr)
  exact step (i := head) (pc' := (rv_next% loadPC [1])) hc first
    (branch.skipSuffix (Early.code (Skip.sites.drop 3)))

theorem recurse (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (k : Cell) (page level : PAddr)
    (pos : s.regs.get 19 = k.va) (one : s.regs.get 21 = 1) (depth : s.regs.get 9 = level)
    (mask : s.regs.get 22 = 0x00fffffffffff000)
    (stack : s.regs.get 2 = t.regs.get 2) (mem : s.mem = t.mem)
    (ptr : k.word &&& 15 = 1 := by decide +kernel)
    (pa : (k.word <<< 2) &&& 0x00fffffffffff000 = page := by decide +kernel) :
    path (GF := GF) cpu cfg loadPC (s.own cpu) (Skip.rows ++ rows) Root.dfsPC
      iprop(∃ y : State, ⌜Descent k page level s t y⌝ ∗ y.own cpu) := by
  have first := load cpu hc covered k pos one ptr
  have last : path (GF := GF) cpu cfg startPC ((tested s k.word).own cpu)
      rows Root.dfsPC ((enter (tested s k.word)).own cpu) := valid cpu hc covered
  apply Binary.path.consequence (first.append last)
  · iintro H; iexact H
  iintro H
  iexists enter (tested s k.word)
  iframe H
  ipureintro
  refine ⟨rfl,?_,depth,rfl,pos,stack,mem⟩
  change (k.word <<< 2) &&& s.regs.get 22 = page
  rw [mask,pa]

theorem fromWalk (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (root : Root.Post u s) (walk : Walk.Post s t) :
    path (GF := GF) cpu cfg loadPC ((Skip.atHigh t).own cpu) (Skip.rows ++ rows) Root.dfsPC
      iprop(∃ y : State, ⌜Post t y⌝ ∗ y.own cpu) := by
  obtain ⟨pos,_,mem⟩ := Skip.high root walk
  refine recurse cpu hc covered .root KA.bootL3 3 pos ?_ ?_ ?_ (Skip.keepHigh t) mem
  · exact (Skip.keepHigh t (k := 21)).trans (Skip.identity root walk).1.mask
  · rw [Skip.keepHigh,walk.nextLevel,Walk.child,root.level]
    decide +kernel
  rw [Skip.keepHigh,walk.regs]
  rfl

theorem fromChild (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (call : Post u s) (walk : Walk.Post s t) :
    path (GF := GF) cpu cfg loadPC ((Walk.atPointer t).own cpu) (Skip.rows ++ rows) Root.dfsPC
      iprop(∃ y : State, ⌜Second t y⌝ ∗ y.own cpu) := by
  obtain ⟨pos,_,depth,mem⟩ := Walk.childCursor call walk
  refine recurse cpu hc covered .child KA.bootL2 2 pos ?_ depth ?_
    (Skip.keeps t Skip.empty Walk.childCount) mem
  · rw [Walk.atPointer,Skip.keeps,walk.regs]
    rfl
  rw [Walk.atPointer,Skip.keeps,walk.regs]
  rfl

end M0.Runtime.Metadata.Borrow.Dive
