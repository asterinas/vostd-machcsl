import M0.Memory.Regions.Normalize.Spec
import M0.Memory.Regions.Normalize.MergeSites
import MachCSL.URunRW

/-! Encode the six disjoint regions of the selected boot and the
arguments to the final return-value copy. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def layoutFor (b : BootConfig) := RegionLayout.ofBoot b KA.linked.physBase.toNat kernelBytes.toNat
def linkedRegions := layoutFor bootConfig
def kernelEnd := BitVec.ofNat 64 linkedRegions.kernelEnd
def dtbEnd := BitVec.ofNat 64 linkedRegions.dtbEnd

def expected := linkedRegions.regions

def encodes (xs : Bytes) (rs : List Region) : Prop :=
  read xs 0x3000 8 = BitVec.ofNat 64 rs.length ∧
    ∀ (i : Nat) (hi : i < rs.length), rs[i].atOffset xs (i * 24)

namespace Merge

def work (xs dst : Bytes) : Memory :=
  [⟨phys tmp, 0x3008, xs⟩, ⟨phys destination, 0x3000, dst⟩]

def startFor (b : BootConfig) (r : RegMap) (xs dst : Bytes) : State :=
  ⟨Reserved.update r (liveFor b), work xs (seedFor b dst (pageUp kernelBytes) (pageUp b.blobBytes))⟩

def program := replay all indices
def rows := code all.flatten

theorem counts : program.length = 863 ∧ rows.length = 165 := by decide +kernel

def ready (r : RegMap) : Prop :=
  r.get 1 = afterMerge ∧ r.get 2 = sp ∧ r.get 10 = Collect.output ∧
  r.get 11 = tmp ∧ r.get 12 = 0x3008

theorem run_ld {i : Site} {ops : List Site} {pc : Addr} {r : RegMap} {a : Addr}
    {n : Nat} {xs : Bytes} {m : Memory} (d rs : Reg) (k : BitVec 12)
    (va npc : Addr) (off : Nat)
    (hp : pc = i.pc) (ha : i.act = .load .ld d rs k) (hn : i.row.npc i.pc = npc)
    (he : effective r rs k = va) (hd : d ≠ 0#5) (hl : legal va 8 = true)
    (hc : (Span.mk a n (fun _ => 0)).covers (physical va) 8 = true)
    (ho : (Span.mk a n (fun _ => 0)).offset (physical va) = off) :
    Early.run pc ⟨r, ⟨a, n, xs⟩ :: m⟩ (i :: ops) =
      Early.run npc ⟨r.set d (read xs off 8), ⟨a,n,xs⟩ :: m⟩ ops := by
  change (Span.mk a n xs).covers (physical va) 8 = true at hc
  change (Span.mk a n xs).offset (physical va) = off at ho
  unfold effective at he
  rw [Early.run, ite_eq_left hp, ha, hn]
  simp only [Act.run, Load.run, Load.width, withWord_eq, applyWord_eq, he, bne_iff_ne, hl,
    Bool.and_true, ite_true, access, hc, Span.set, Span.read, ho, Option.map_some]
  rw [ite_eq_left hd]
  rfl

end Merge
end M0.Regions.Normalize
