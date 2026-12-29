import M0.Runtime.Metadata.Borrow.Skip.Range

/-! Both empty runs in the Sv48 root are separated by the
bootstrap direct map. Their values come from the loaded image. -/
namespace M0.Runtime.Metadata.Borrow.Skip
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Walk (loadPC)
open Rust.PostFdt (words)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

def base := KA.rootPageTable + 8
def count : Nat := 255
def empty : Nat → PAddr := fun _ => 0

def secondBase := KA.rootPageTable + 0x808
def secondCount : Nat := 254

def clearRange (img : Image) (a : PAddr) (n : Nat) :=
  img.dataLayout a (8*n) false &&
    (List.range (8*n)).all (fun j => img.boot.byte (a.toNat+j) == 0)

def rootClear (img : Image) :=
  clearRange img base count && clearRange img secondBase secondCount

def Positions (first a stop : PAddr) (n : Nat) :=
  (List.range n).all fun j =>
    let v := first + BitVec.ofNat 64 (8*j)
    decide (legal v 8 imageBank = true ∧ v + 8 ≠ stop ∧
      physical v = a + BitVec.ofNat 64 (8*j))

variable {s t u : State}

theorem advanceKeeps (s : State) (pte : PAddr) {k : BitVec 5}
    (hx : k ≠ 10 := by decide) (hy : k ≠ 11 := by decide) (hz : k ≠ 19 := by decide) :
    (advance s pte).regs.get k = s.regs.get k := by
  simp only [advance,RegMap.get,RegMap.set,ite_eq_right hx,ite_eq_right hy,ite_eq_right hz]

theorem keeps (s : State) (w : Nat → PAddr) (n : Nat) {k : BitVec 5}
    (hx : k ≠ 10 := by decide) (hy : k ≠ 11 := by decide) (hz : k ≠ 19 := by decide) :
    (after s w n).regs.get k = s.regs.get k := by
  induction n with
  | zero => rfl
  | succ n ih => exact (advanceKeeps _ _ hx hy hz).trans ih

def scanned (s : State) := after (advance s (bootLeaf 0)) empty count

theorem limit (root : Root.Post u s) (walk : Walk.Post s t) :
    (scanned t).regs.get 19 = Walk.cursorAt KA.rootPageTable 256 ∧
    (scanned t).regs.get 20 = Walk.cursorAt KA.rootPageTable 512 ∧ (scanned t).mem = t.mem := by
  obtain ⟨a,b,_,e⟩ := progress (advance t (bootLeaf 0)) empty count
  rw [(identity root walk).2.2] at a
  have endPage := walk.endPage
  rw [Walk.start,root.root] at endPage
  exact ⟨a,b.trans endPage,e⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem skipEmpty (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) {a first stop : PAddr} {n : Nat}
    (pos : s.regs.get 19 = first) (last : s.regs.get 20 = stop)
    (one : s.regs.get 21 = 1) (ok : Positions first a stop n = true) :
    path (GF := GF) cpu cfg loadPC iprop(s.own cpu ∗ words a n empty)
      rows loadPC iprop((after s empty n).own cpu ∗ words a n empty) := by
  refine consecutive cpu hc covered ?_
  intro i hi
  obtain ⟨cursor,bound,mask,_⟩ := progress s empty i
  rw [pos] at cursor
  obtain ⟨access,more,addr⟩ := of_decide_eq_true
    (List.all_eq_true.mp ok _ (List.mem_range.mpr hi))
  refine ⟨⟨?_,mask.trans one,by unfold empty; decide +kernel,?_⟩,?_⟩
  · rw [cursor]; exact access
  · rw [cursor,bound,last]; exact more
  rw [address,cursor]
  exact addr

theorem toLinear (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (root : Root.Post u s) (walk : Walk.Post s t) :
    path (GF := GF) cpu cfg loadPC iprop((advance t (bootLeaf 0)).own cpu ∗ words base count empty)
      rows loadPC iprop((scanned t).own cpu ∗ words base count empty) := by
  obtain ⟨ok,_,first⟩ := identity root walk
  have endPage := walk.endPage
  rw [Walk.start,root.root] at endPage
  exact skipEmpty cpu hc covered first (stop := Walk.cursorAt KA.rootPageTable 512)
    endPage ok.mask (by decide +kernel)

end M0.Runtime.Metadata.Borrow.Skip
