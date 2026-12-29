import M0.Runtime.Metadata.Borrow.Tree.Physical
import M0.Runtime.Metadata.Borrow.Tree.Geometry

/-! Reassemble the software path in the form consumed by MachCSL.
The PTE addresses and non-leaf values are derived from the frames,
without storing a second list of page table pages in the invariant. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def hardware (t : Top) (u : Middle) (f : Leaf) : OwnedPath where
  base := fun
    | 0 => ppn f.page
    | 1 => ppn u.page
    | 2 => ppn t.page
    | _ => KA.rootPPN
  frac := fun _ => .own 1

variable {b : BootConfig} {m : Model} {i : PAddr} {k : Nat} {t : Top} {u : Middle} {f : Leaf}

theorem Frames.locations (path : Frames b m (target b i) t u f)
    (g : Geometry b i k) :
    (hardware t u f).addr (vpn (target b i)) 3 = Lookup.rootPA ∧
    (hardware t u f).addr (vpn (target b i)) 2 = wordAt t.page (index3 (target b i)) ∧
    (hardware t u f).addr (vpn (target b i)) 1 = wordAt u.page (index2 (target b i)) ∧
    (hardware t u f).addr (vpn (target b i)) 0 = wordAt f.page (index1 (target b i)) := by
  simp only [OwnedPath.addr,hardware,g.root,pteWord path.p3,pteWord path.p2,
    pteWord path.p1,g.top,g.middle,g.last]
  decide +kernel

variable [Board]

theorem Frames.valid [BootWindow] (path : Frames b m (target b i) t u f)
    (p : Plan b) (ram : b.ram.Within machine.ram) (g : Geometry b i k) :
    (hardware t u f).valid (vpn (target b i + BitVec.ofNat 64 k)) 3 := by
  rw [g.same]
  obtain ⟨root,top,mid,last⟩ := path.locations g
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · rw [last]
    exact wordOk p ram path.p1 (slotBound _ 9)
  · rw [mid]
    exact wordOk p ram path.p2 (slotBound _ 18)
  · rw [top]
    exact wordOk p ram path.p3 (slotBound _ 27)
  rw [root]
  exact ⟨BootWindow.ram (by decide +kernel),by decide +kernel⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def pathWords (p : OwnedPath) (va x : PAddr) : IProp GF := iprop%
  p.ptrs (vpn va) 3 ∗ bytesPointsTo (p.addr (vpn va) 0) 8 (DFrac.own 1) x

theorem Frames.hardwareWords (path : Frames b m (target b i) t u f)
    (g : Geometry b i k) (x : PAddr) :
    pathWords (GF := GF) (hardware t u f) (target b i + BitVec.ofNat 64 k) x
      ⊣⊢ cells t u f (target b i) x := by
  obtain ⟨root,top,mid,last⟩ := path.locations g
  simp only [pathWords,g.same,OwnedPath.ptrs,root,top,mid,last,cells,
    Captured.pointer path.p3,Captured.pointer path.p2,Captured.pointer path.p1]
  simp only [hardware,ptrWithRSW_zero,ppn]
  constructor
  · iintro ⟨⟨Hr,Ht,Hm,_⟩,Hf⟩
    iframe Hr Ht Hm Hf
  iintro ⟨Hr,Ht,Hm,Hf⟩
  iframe Hr Ht Hm Hf

theorem Frames.borrow (path : Frames b m (target b i) t u f)
    (g : Geometry b i k) :
    own (GF := GF) m ⊢
      pathWords (hardware t u f) (target b i + BitVec.ofNat 64 k) (lookup m (target b i)) ∗
      (∀ x : PAddr, pathWords (hardware t u f) (target b i + BitVec.ofNat 64 k) x -∗
        own (putValue t u f (target b i) x)) := by
  apply path.expose.trans
  iintro ⟨Hwords,Hclose⟩
  isplitl [Hwords]
  · iapply (path.hardwareWords g _).2
    iexact Hwords
  iintro %x Hwords
  iapply Hclose
  iapply (path.hardwareWords g x).1
  iexact Hwords

end M0.Runtime.Metadata.Borrow.Tree
