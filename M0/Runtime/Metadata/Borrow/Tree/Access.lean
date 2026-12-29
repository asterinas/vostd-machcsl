import M0.Runtime.Metadata.Borrow.Tree.Owned

/-! Public access rule for an established mapping. A caller chooses a
byte inside the completed prefix and receives the actual Sv48 walk
resources. Giving back the same PTE preserves the entire prefix. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

variable [Board]

structure Maps (p : OwnedPath) (va pa : PAddr) (frame : BitVec 44) : Prop where
  root : p.base 3 = KA.rootPPN
  valid : p.valid (vpn va) 3
  canonical : PagingMode.sv48.canonical va
  physical : paOf frame va = pa

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  {b : BootConfig} {n : Nat} {i word : PAddr} {k : Nat} {content : Nat → PAddr}

def region (b : BootConfig) (n : Nat) (content : Nat → PAddr) : IProp GF := iprop%
  ∃ m, ⌜Uniform b n m content⌝ ∗ own m

theorem Uniform.pack {m : Model} (h : Uniform b n m content) :
    own (GF := GF) m ⊢ region b n content := by
  iintro Hm
  unfold region
  iexists m
  iframe Hm
  ipureintro
  exact h

theorem borrow [BootWindow] (p : Plan b) (covered : Descriptor.covered b)
    (ram : b.ram.Within machine.ram) (prior : i.toNat < n) (hk : k < 4096) :
    region (GF := GF) b n content ⊢
      ∃ path, ⌜Maps path (target b i + BitVec.ofNat 64 k)
        (pagePA b i + BitVec.ofNat 64 k) (ppn (pagePA b i))⌝ ∗
      pathWords path (target b i + BitVec.ofNat 64 k) (content i.toNat) ∗
      (∀ x : PAddr, pathWords path (target b i + BitVec.ofNat 64 k) x -∗
        region b n (setWord content i.toNat x)) := by
  unfold region
  iintro ⟨%m,%uniform,Hm⟩
  have hi := (loopBound p.valid).mpr (Nat.lt_of_lt_of_le prior uniform.bound)
  have geo := geometry p covered hi hk
  obtain ⟨t,u,f,path⟩ := uniform.frames p covered prior
  iexists hardware t u f
  isplitr
  · ipureintro
    exact ⟨rfl,path.valid p ram geo,geo.canonical,geo.physical⟩
  have access := path.borrow (GF := GF) geo
  rw [uniform.mapped p covered prior] at access
  icases access $$ Hm with ⟨Hwords,Hclose⟩
  iframe Hwords
  iintro %x Hwords
  have packed := (uniform.replace prior (route p covered hi) path x).pack (GF := GF)
  unfold region at packed
  iapply packed
  iapply Hclose
  iexact Hwords

theorem descriptor [BootWindow] (p : Plan b) (covered : Descriptor.covered b)
    (ram : b.ram.Within machine.ram) (hi : i < Descriptor.pages b) (hk : k < 4096) :
    region (GF := GF) b (Demand.total b) (contents b word) ⊢
      ∃ path, ⌜Maps path (target b i + BitVec.ofNat 64 k)
        (pagePA b i + BitVec.ofNat 64 k) (ppn (pagePA b i))⌝ ∗
      pathWords path (target b i + BitVec.ofNat 64 k)
        (mkPte (ppn (pagePA b i)) (flags word)) ∗
      (pathWords path (target b i + BitVec.ofNat 64 k)
        (mkPte (ppn (pagePA b i)) (flags word)) -∗ region b (Demand.total b) (contents b word)) := by
  have value : contents b word i.toNat = mkPte (ppn (pagePA b i)) (flags word) := by
    rw [contents,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact encoded (descriptorPage p covered hi) word
  rw [← value]
  apply (borrow p covered ram ((loopBound p.valid).mp hi) hk).trans
  iintro ⟨%path,%map,Hwords,Hclose⟩
  iexists path
  iframe Hwords
  isplitr
  · ipureintro
    exact map
  iintro Hwords
  ispecialize Hclose $$ %(contents b word i.toNat) Hwords
  rw [setWord_same]
  iexact Hclose

end M0.Runtime.Metadata.Borrow.Tree
