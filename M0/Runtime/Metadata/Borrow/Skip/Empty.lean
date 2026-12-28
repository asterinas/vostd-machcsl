import M0.Runtime.Metadata.Borrow.Skip.Range

/-! The first 255 entries after the identity leaf end just before
the bootstrap direct map. Their values come from the loaded image. -/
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

def rootClear (img : Image) :=
  img.dataLayout base (8*count) false &&
    (List.range (8*count)).all (fun j => img.boot.byte (base.toNat+j) == 0)

private def ptr (i : Nat) : PAddr := 0xffff800080201008 + BitVec.ofNat 64 (8 * i)

private theorem positions (i : Nat) (hi : i < count) :
    legal (ptr i) 8 imageBank = true ∧ ptr i + 8 ≠ 0xffff800080202000 ∧
      physical (ptr i) = base + BitVec.ofNat 64 (8 * i) := by
  have all : (List.range count).all (fun j => decide
    (legal (ptr j) 8 imageBank = true ∧ ptr j + 8 ≠ 0xffff800080202000 ∧
      physical (ptr j) = base + BitVec.ofNat 64 (8*j))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_range.mpr hi))

variable {s t u : State}

def scanned (s : State) := after (advance s (bootLeaf 0)) empty count

theorem limit (root : Root.Post u s) (walk : Walk.Post s t) :
    (scanned t).regs.get 19 = 0xffff800080201800 ∧
    (scanned t).regs.get 20 = 0xffff800080202000 ∧ (scanned t).mem = t.mem := by
  obtain ⟨a,b,_,e⟩ := progress (advance t (bootLeaf 0)) empty count
  rw [(identity root walk).2.2] at a
  have endPage := walk.endPage
  rw [Walk.start,root.root] at endPage
  exact ⟨a,b.trans endPage,e⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem toLinear (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (root : Root.Post u s) (walk : Walk.Post s t) :
    path (GF := GF) cpu cfg loadPC iprop((advance t (bootLeaf 0)).own cpu ∗ words base count empty)
      rows loadPC iprop((scanned t).own cpu ∗ words base count empty) := by
  refine consecutive cpu hc covered ?_
  intro i hi
  obtain ⟨pos,last,mask,_⟩ := progress (advance t (bootLeaf 0)) empty i
  obtain ⟨ok,_,first⟩ := identity root walk
  rw [first] at pos
  have endPage := walk.endPage
  rw [Walk.start,root.root] at endPage
  obtain ⟨access,more,addr⟩ := positions i hi
  refine ⟨⟨?_,mask.trans ok.mask,by unfold empty; decide +kernel,?_⟩,?_⟩
  · rw [pos]; exact access
  · rw [pos,last.trans endPage]; exact more
  rw [address,pos]
  exact addr

end M0.Runtime.Metadata.Borrow.Skip
