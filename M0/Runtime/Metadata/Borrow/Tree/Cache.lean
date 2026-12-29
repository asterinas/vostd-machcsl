import MachCSL.Supervisor.Tracking
import M0.Runtime.Metadata.Borrow.Tree.Owned

/-! When the kernel starts using descriptor addresses, extend the TLB
invariant to record precisely which high-half hits can be admitted.
The location of each PTE comes from the allocated tree itself. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured LeanRV64D M0.Mapped

def mapping (b : BootConfig) (i : PAddr) : SupervisorLeaf :=
  ⟨ppn (pagePA b i),.rw,true⟩

def location (m : Model) (va : PAddr) : Option PAddr :=
  ((leaf m va).map Table.page).map fun a => wordAt a (index1 va)

def accept (b : BootConfig) (m : Model) (q : BitVec PagingMode.sv48.vpnBits) (e : TLB_Entry) : Prop :=
  outsideBoot q e ∨
    ∃ i < Descriptor.pages b, q = vpn (target b i) ∧
      ∃ addr a d, location m (target b i) = some addr ∧ e = (mapping b i).entry q a d addr

abbrev Tracked (b : BootConfig) (m : Model) (rsw : Nat → BitVec 2) (tlb : Tlb) :=
  (highWithRSW rsw).Tracked linearMapping (accept b m) tlb

variable {b : BootConfig} {m : Model} {i j va : PAddr} {k : Nat}
    {t : Top} {u : Middle} {f : Leaf} {rsw : Nat → BitVec 2} {tlb : Tlb}

theorem word_eq (b : BootConfig) (i word : PAddr) :
    (mapping b i).word (ad word) (ad word) = mkPte (ppn (pagePA b i)) (flags word) := by
  rw [SupervisorLeaf.canonical]
  apply congrArg (mkPte (ppn (pagePA b i)))
  simp only [ad,flags,mapping,SupervisorLeaf.flags]
  cases PageEntry.enabled (Borrow.Leaf.byte word) <;> decide +kernel

theorem vpn_unique (p : Plan b) (cov : Descriptor.covered b)
    (hi : i < Descriptor.pages b) (hj : j < Descriptor.pages b)
    (eq : vpn (target b i) = vpn (target b j)) : i = j := by
  have g := geometry p cov hi (show 0 < 4096 by decide)
  have w := geometry p cov hj (show 0 < 4096 by decide)
  apply (route_injective p cov hi hj).mp
  rw [position_eq,parent_eq,← g.top,← g.middle,← g.last,eq,w.top,w.middle,w.last]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem Frames.location_eq (path : Frames b m (target b i) t u f)
    (g : Geometry b i k) :
    location m (target b i) =
      some ((hardware t u f).addr (vpn (target b i + BitVec.ofNat 64 k)) 0) := by
  rw [g.same,(path.locations g).2.2.2,location,path.trail.oldLeaf rfl,path.last]
  rfl

theorem Frames.accept_eq (path : Frames b m va t u f) (x : PAddr) :
    accept b (putValue t u f va x) = accept b m := by
  funext q e
  simp only [accept,location,path.leafPage]

theorem start (b : BootConfig) (m : Model)
    (cold : (highWithRSW rsw).Tracked linearMapping outsideBoot tlb) : Tracked b m rsw tlb :=
  cold.weaken fun _ _ h => .inl h

private theorem otherRoot (g : Geometry b i k) (rsw : Nat → BitVec 2) :
    vpnIdx (vpn (target b i + BitVec.ofNat 64 k)) 3 ≠ vpnIdx (highWithRSW rsw).vpn 3 ∧
    vpnIdx (vpn (target b i + BitVec.ofNat 64 k)) 3 ≠ vpnIdx linearMapping.vpn 3 := by
  rw [g.same,g.root]
  change 448 ≠ vpnIdx (PagingMode.sv48.vpnOf highPC) 3 ∧ _
  decide +kernel

theorem Frames.coherent (path : Frames b m (target b i) t u f)
    (p : Plan b) (cov : Descriptor.covered b) (hi : i < Descriptor.pages b)
    (g : Geometry b i k) (cache : Tracked b m rsw tlb) :
    (mapping b i).cached tlb (vpn (target b i + BitVec.ofNat 64 k))
      ((hardware t u f).addr (vpn (target b i + BitVec.ofNat 64 k)) 0) := by
  intro ent slot hit
  obtain ⟨away,far⟩ := otherRoot g rsw
  rcases cache.2 _ _ slot hit away far with low | ⟨j,hj,eq,addr,a,d,atPte,entry⟩
  · rw [outsideBoot,g.same,g.root] at low
    exact (by decide : (448#9).getLsbD 8 ≠ false) low |>.elim
  rw [g.same] at eq
  obtain rfl := vpn_unique p cov hi hj eq
  rw [path.location_eq g] at atPte
  obtain rfl := Option.some.inj atPte
  exact ⟨a,d,entry⟩

theorem Frames.filled (path : Frames b m (target b i) t u f)
    (hi : i < Descriptor.pages b) (g : Geometry b i k) (cache : Tracked b m rsw tlb)
    {a d a' d' : BitVec 1} {tlb' : Tlb} {acc : MemoryAccessType mem_payload}
    (result : (mapping b i).Effect (vpn (target b i + BitVec.ofNat 64 k))
      ((hardware t u f).addr (vpn (target b i + BitVec.ofNat 64 k)) 0) acc a d tlb a' d' tlb') :
    Tracked b (putValue t u f (target b i) ((mapping b i).word a' d')) rsw tlb' := by
  unfold Tracked
  rw [path.accept_eq]
  obtain ⟨away,far⟩ := otherRoot g rsw
  exact cache.after (disjointMappings (.own 1)) away far
    (.inr ⟨i,hi,g.same,_,a',d',path.location_eq g,rfl⟩) result

end M0.Runtime.Metadata.Borrow.Tree
