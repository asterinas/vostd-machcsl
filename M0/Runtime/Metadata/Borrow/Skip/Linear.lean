import M0.Boot.Paging.SharedRead
import M0.Runtime.Metadata.Borrow.Skip.Empty

/-! The walker reaches the PTE of the linear mapping while using it.
Return the translation resources intact after the read. -/
namespace M0.Runtime.Metadata.Borrow.Skip
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Walk (loadPC)
open Iris Iris.BI
open Rust.PostFdt (words)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State}

def atGap (t : State) := advance (scanned t) (bootLeaf 0)

private theorem gapAfter
    (h : s.regs.get 19 = 0xffff800080201800 ∧ s.regs.get 20 = 0xffff800080202000 ∧ s.mem = t.mem) :
    (advance s (bootLeaf 0)).regs.get 19 = 0xffff800080201808 ∧
    (advance s (bootLeaf 0)).regs.get 20 = 0xffff800080202000 ∧ (advance s (bootLeaf 0)).mem = t.mem := by
  refine ⟨?_,h.2⟩
  change s.regs.get 19 + 8 = _
  rw [h.1]
  decide +kernel

theorem gap (root : Root.Post u s) (walk : Walk.Post s t) :
    (atGap t).regs.get 19 = 0xffff800080201808 ∧
    (atGap t).regs.get 20 = 0xffff800080202000 ∧ (atGap t).mem = t.mem := by
  exact gapAfter (s := scanned t) (t := t) (limit root walk)

def atHigh (t : State) := after (atGap t) empty secondCount

theorem high (root : Root.Post u s) (walk : Walk.Post s t) :
    (atHigh t).regs.get 19 = 0xffff800080201ff8 ∧
    (atHigh t).regs.get 20 = 0xffff800080202000 ∧ (atHigh t).mem = t.mem := by
  obtain ⟨pos,last,_,mem⟩ := progress (atGap t) empty secondCount
  obtain ⟨a,b,c⟩ := gap root walk
  rw [a] at pos
  exact ⟨pos,last.trans b,mem.trans c⟩

theorem keepGap (t : State) {k : BitVec 5}
    (hx : k ≠ 10 := by decide) (hy : k ≠ 11 := by decide) (hz : k ≠ 19 := by decide) :
    (atGap t).regs.get k = t.regs.get k := by
  have adv (z : State) : (advance z (bootLeaf 0)).regs.get k = z.regs.get k := by
    simp only [advance,RegMap.get,RegMap.set,ite_eq_right hx,ite_eq_right hy,ite_eq_right hz]
  rw [atGap,adv,scanned,keeps _ _ _ hx hy hz,adv]

theorem keepHigh (t : State) {k : BitVec 5}
    (hx : k ≠ 10 := by decide) (hy : k ≠ 11 := by decide) (hz : k ≠ 19 := by decide) :
    (atHigh t).regs.get k = t.regs.get k := by
  rw [atHigh,keeps _ _ _ hx hy hz,keepGap _ hx hy hz]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem linear (cpu : CPU) (hc : Config (GF := GF) cfg) (covered : imageBank.Within machine.ram)
    (h : Ready imageBank s (bootLeaf 0)) (pos : s.regs.get 19 = 0xffff800080201800) :
    path (GF := GF) cpu cfg loadPC (s.own cpu) rows loadPC ((advance s (bootLeaf 0)).own cpu) := by
  let head := (sites.head (by decide +kernel)).row
  have load := readLinearEntry cpu hc loadPC (loadPC+4) 10 19 (by decide) s.regs pos (owns s.mem)
  have tail : Early.run (loadPC+4) (s.set 10 (bootLeaf 0)) sites.tail imageBank =
      some (loadPC,advance s (bootLeaf 0)) :=
    Instruction.link (ops := ops.tail) (by kernel_rfl) (afterLoad h s.mem)
  have rest := Early.run_pathIn covered cpu cfg hc _ _ _ _ _ tail
  exact step (i := head) (pc' := loadPC+4) hc load rest

theorem throughLinear (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (root : Root.Post u s) (walk : Walk.Post s t) :
    path (GF := GF) cpu cfg loadPC ((scanned t).own cpu) rows loadPC ((atGap t).own cpu) := by
  obtain ⟨pos,last,_⟩ := limit root walk
  have mask := (progress (advance t (bootLeaf 0)) empty count).2.2.1
  apply linear cpu hc covered _ pos
  refine ⟨?_,mask.trans (identity root walk).1.mask,by decide +kernel,?_⟩
  · rw [pos]
    decide +kernel
  rw [pos,last]
  decide +kernel

theorem toHigh (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (root : Root.Post u s) (walk : Walk.Post s t) :
    path (GF := GF) cpu cfg loadPC
      iprop((atGap t).own cpu ∗ words secondBase secondCount empty) rows loadPC
      iprop((atHigh t).own cpu ∗ words secondBase secondCount empty) := by
  obtain ⟨pos,last,_⟩ := gap root walk
  have mask : (atGap t).regs.get 21 = 1 :=
    (keepGap t (k := 21)).trans (identity root walk).1.mask
  exact skipEmpty cpu hc covered pos last mask (by decide +kernel)

end M0.Runtime.Metadata.Borrow.Skip
